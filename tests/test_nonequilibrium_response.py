"""Exact and randomized unit tests for ``solved.nonequilibrium_response``.

Uses only Python stdlib ``unittest.TestCase`` (no external test runner required).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved import nonequilibrium_response as nr


class ExactWitnessAndCeilingsTests(unittest.TestCase):
    def test_exact_rational_witness_attains_both_ceilings(self):
        """Theorem 2(3): (u, u*t, t, 1) attains exact rational equality in both bounds."""
        for u in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(7, 3), Fraction(5)):
            for t in (Fraction(1), Fraction(4, 3), Fraction(2), Fraction(5, 2), Fraction(9)):
                a0, b0, a1, b1 = nr.exact_rational_witness(u, t)
                self.assertEqual((a1 * b0) / (a0 * b1), t * t)

                r1 = nr.rank1_response(a0, b0, a1, b1, 1)
                rc = nr.rank1_response(a0, b0, a1, b1, u * u)
                self.assertEqual(r1, (u + t) / ((u + 1) * (t + 1)))
                self.assertEqual(rc, (1 + u * t) / ((u + 1) * (t + 1)))

                # Exact rational odds-ratio equality: ((1 + u*t) / (u + t))^2
                odds = nr.rank1_odds_ratio(a0, b0, a1, b1, 1, u * u)
                expected_odds = ((1 + u * t) / (u + t)) ** 2
                self.assertEqual(odds, expected_odds)

                # Exact rational two-tanh shift equality: ((u-1)/(u+1)) * ((t-1)/(t+1))
                expected_shift = ((u - 1) / (u + 1)) * ((t - 1) / (t + 1))
                self.assertEqual(rc - r1, expected_shift)

                # Float ceilings agree to machine precision
                delta = 2.0 * math.log(float(u))
                affinity = 2.0 * math.log(float(t))
                self.assertAlmostEqual(
                    float(odds), nr.nonlinear_odds_ratio_ceiling(delta, affinity), places=11
                )
                self.assertAlmostEqual(
                    float(rc - r1),
                    nr.nonlinear_occupancy_shift_ceiling(delta, affinity),
                    places=12,
                )

    def test_strict_sublinear_dominance_and_duality(self):
        """Theorem 2(1): exact nonlinear log-odds is symmetric and strictly beats OGH linear and min."""
        grid = [1e-3, 0.1, 0.5, 1.0, 2.0, 4.0, 8.0, 10.0, 20.0, 40.0]
        for delta in grid:
            for affinity in grid:
                nl = nr.nonlinear_log_odds_ceiling(delta, affinity)
                nl_swapped = nr.nonlinear_log_odds_ceiling(affinity, delta)
                lin = nr.linear_ogh_log_odds_ceiling(delta, affinity)
                self.assertAlmostEqual(nl, nl_swapped, places=12)
                self.assertGreater(nl, 0.0)
                self.assertLess(nl, lin)
                self.assertLess(nl, min(delta, affinity))

    def test_equilibrium_zero_affinity_gives_zero_response(self):
        """At F = 0 (detailed balance), symmetric barrier shifts produce zero response."""
        for delta in (0.0, 0.5, 5.0, 25.0):
            self.assertAlmostEqual(nr.nonlinear_odds_ratio_ceiling(delta, 0.0), 1.0, places=14)
            self.assertAlmostEqual(nr.nonlinear_log_odds_ceiling(delta, 0.0), 0.0, places=14)
            self.assertAlmostEqual(nr.nonlinear_occupancy_shift_ceiling(delta, 0.0), 0.0, places=14)

    def test_minimum_cycle_affinity_inverts_ceiling(self):
        """Theorem 5: F_min exactly inverts the nonlinear odds-ratio ceiling and detects impossibility."""
        for delta in (0.5, 2.0, 4.0, 8.0, 12.0):
            for frac in (0.05, 0.25, 0.5, 0.8, 0.99):
                r_req = math.exp(frac * delta)
                f_min = nr.min_cycle_affinity_for_odds_ratio(delta, r_req)
                self.assertGreater(f_min, 0.0)
                recovered = nr.nonlinear_odds_ratio_ceiling(delta, f_min)
                self.assertAlmostEqual(recovered, r_req, delta=1e-9 * r_req)
            # Kinetic impossibility at and above exp(delta)
            with self.assertRaises(ValueError):
                nr.min_cycle_affinity_for_odds_ratio(delta, math.exp(delta))
            with self.assertRaises(ValueError):
                nr.min_cycle_affinity_for_odds_ratio(delta, 1.5 * math.exp(delta))

    def test_worked_table_values(self):
        """Verify representative values reported in PROOF.md."""
        self.assertAlmostEqual(nr.nonlinear_log_odds_ceiling(4.0, 8.0), 3.7511, places=4)
        self.assertAlmostEqual(nr.nonlinear_log_odds_ceiling(8.0, 4.0), 3.7511, places=4)
        self.assertAlmostEqual(nr.linear_ogh_log_odds_ceiling(8.0, 4.0), 6.0928, places=4)
        self.assertAlmostEqual(nr.nonlinear_occupancy_shift_ceiling(4.0, 4.0), 0.5800, places=4)
        self.assertAlmostEqual(nr.min_cycle_affinity_for_odds_ratio(6.0, 100.0), 5.9730, places=4)


class Rank1RandomizedTests(unittest.TestCase):
    def test_random_rank1_systems_obey_all_bounds(self):
        """Theorems 1, 2(2), 3, 5 verified across 300 randomized rank-1 systems."""
        rng = random.Random(20261129)
        for _ in range(300):
            a0 = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            b0 = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            a1 = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            b1 = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            s = Fraction(rng.randint(1, 30), rng.randint(1, 30))
            c = Fraction(rng.randint(1, 40), rng.randint(1, 40))

            ratio = (a1 * b0) / (a0 * b1)
            affinity = abs(math.log(float(ratio)))
            delta = abs(math.log(float(c)))

            r0 = nr.rank1_response(a0, b0, a1, b1, s)
            r1 = nr.rank1_response(a0, b0, a1, b1, c * s)
            odds = nr.rank1_odds_ratio(a0, b0, a1, b1, s, c)
            odds_max = max(float(odds), 1.0 / float(odds))

            # Theorem 1: nonlinear odds-ratio ceiling
            odds_ceil = nr.nonlinear_odds_ratio_ceiling(delta, affinity)
            self.assertLessEqual(odds_max, odds_ceil * (1.0 + 1e-11))

            # Theorem 2(2): two-tanh occupancy-shift ceiling
            shift_ceil = nr.nonlinear_occupancy_shift_ceiling(delta, affinity)
            self.assertLessEqual(abs(float(r1 - r0)), shift_ceil + 1e-12)

            # Theorem 3: infinitesimal OGH bound
            sd = abs(float(nr.rank1_semilog_derivative(a0, b0, a1, b1, s)))
            ogh = float(r0 * (1 - r0)) * math.tanh(0.25 * affinity)
            self.assertLessEqual(sd, ogh + 1e-12)
            self.assertLessEqual(sd, 0.25 * math.tanh(0.25 * affinity) + 1e-12)

            # Theorem 5: if odds_max > 1 + 1e-9, F >= F_min(delta, odds_max)
            if delta > 0.0 and odds_max > 1.0 + 1e-9:
                f_min = nr.min_cycle_affinity_for_odds_ratio(delta, odds_max)
                self.assertLessEqual(f_min, affinity + 1e-9)


class MarkovRingFirstPrinciplesTests(unittest.TestCase):
    def test_exact_master_equation_and_cycle_affinity_on_n_rings(self):
        """Theorem 6: exact Fraction verification on N = 2, 3, 4, 5, 6 Markov rings."""
        rng = random.Random(4242)
        for n_states in (2, 3, 4, 5, 6):
            for _ in range(12):
                kf = [Fraction(rng.randint(1, 15), rng.randint(1, 7)) for _ in range(n_states)]
                kb = [Fraction(rng.randint(1, 15), rng.randint(1, 7)) for _ in range(n_states)]

                # Theorem 6(1): exact zero master-equation residuals & constant edge flux
                residuals = nr.ring_master_equation_residuals(kf, kb)
                self.assertEqual(residuals, [Fraction(0)] * n_states)

                rho = nr.ring_steady_weights(kf, kb)
                pf = Fraction(1)
                pb = Fraction(1)
                for f_i, b_i in zip(kf, kb):
                    pf *= f_i
                    pb *= b_i
                for r in range(n_states):
                    flux_r = rho[r] * kf[r] - rho[(r + 1) % n_states] * kb[r]
                    self.assertEqual(flux_r, pf - pb)

                ratio_frac, affinity_signed = nr.ring_cycle_affinity(kf, kb)
                affinity = abs(affinity_signed)
                hi_bound = max(ratio_frac, Fraction(1) / ratio_frac)
                lo_bound = Fraction(1) / hi_bound

                # Check every proper non-empty subset A for N <= 4, or random subsets for N = 5, 6
                if n_states <= 4:
                    subsets = [
                        {v for v in range(n_states) if (mask >> v) & 1}
                        for mask in range(1, (1 << n_states) - 1)
                    ]
                else:
                    subsets = [
                        {0},
                        {0, 2},
                        {1, 3, n_states - 1},
                    ]

                c = Fraction(rng.randint(1, 20), rng.randint(1, 10))
                delta = abs(math.log(float(c)))
                kf_p = [c * kf[0], *kf[1:]]
                kb_p = [c * kb[0], *kb[1:]]
                pi = nr.ring_steady_distribution(kf, kb)
                pi_p = nr.ring_steady_distribution(kf_p, kb_p)

                for subset in subsets:
                    # Theorem 6(2): exact rational cycle-affinity partition bound
                    a0, b0, a1, b1 = nr.ring_edge_partition(kf, kb, subset, edge=0)
                    cross = (a1 * b0) / (a0 * b1)
                    self.assertGreaterEqual(cross, lo_bound)
                    self.assertLessEqual(cross, hi_bound)

                    # Exact identity: perturbed N-ring occupancy == rank1_response(..., c)
                    r_a = sum((pi[i] for i in subset), Fraction(0))
                    r_a_p = sum((pi_p[i] for i in subset), Fraction(0))
                    self.assertEqual(r_a, nr.rank1_response(a0, b0, a1, b1, 1))
                    self.assertEqual(r_a_p, nr.rank1_response(a0, b0, a1, b1, c))

                    # Theorem 6(3): end-to-end nonlinear odds-ratio & two-tanh shift ceilings
                    odds = (r_a_p * (1 - r_a)) / (r_a * (1 - r_a_p))
                    odds_max = max(float(odds), 1.0 / float(odds))
                    self.assertLessEqual(
                        odds_max, nr.nonlinear_odds_ratio_ceiling(delta, affinity) * (1.0 + 1e-11)
                    )
                    self.assertLessEqual(
                        abs(float(r_a_p - r_a)),
                        nr.nonlinear_occupancy_shift_ceiling(delta, affinity) + 1e-12,
                    )

    def test_multi_edge_sequential_perturbation_on_4_ring(self):
        """Theorem 4: sequential multi-edge perturbations obey the telescopic product/tanh law."""
        rng = random.Random(9999)
        kf = [Fraction(3), Fraction(5), Fraction(2), Fraction(7)]
        kb = [Fraction(1), Fraction(1), Fraction(2), Fraction(1)]
        subset = {0, 1}
        pi0 = nr.ring_steady_distribution(kf, kb)
        r0 = sum((pi0[i] for i in subset), Fraction(0))

        deltas = []
        affinities = []
        cur_kf = list(kf)
        cur_kb = list(kb)
        for edge in range(4):
            c = Fraction(rng.randint(1, 15), rng.randint(1, 5))
            _, aff = nr.ring_cycle_affinity(cur_kf, cur_kb)
            deltas.append(abs(math.log(float(c))))
            affinities.append(abs(aff))
            cur_kf[edge] *= c
            cur_kb[edge] *= c

        pi_end = nr.ring_steady_distribution(cur_kf, cur_kb)
        r_end = sum((pi_end[i] for i in subset), Fraction(0))
        odds_ceil, shift_ceil = nr.multi_edge_ceilings(deltas, affinities)
        odds = (r_end * (1 - r0)) / (r0 * (1 - r_end))
        odds_max = max(float(odds), 1.0 / float(odds))
        self.assertLessEqual(odds_max, odds_ceil * (1.0 + 1e-11))
        self.assertLessEqual(abs(float(r_end - r0)), shift_ceil + 1e-12)


class ValidationEdgeCasesTests(unittest.TestCase):
    def test_invalid_inputs_raise_value_error(self):
        with self.assertRaises(ValueError):
            nr.rank1_response(0, 1, 1, 1, 1)
        with self.assertRaises(ValueError):
            nr.rank1_response(1, 1, 1, 1, -1)
        with self.assertRaises(ValueError):
            nr.exact_rational_witness(Fraction(1, 2), Fraction(2))
        with self.assertRaises(ValueError):
            nr.exact_rational_witness(Fraction(2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            nr.nonlinear_odds_ratio_ceiling(-0.1, 1.0)
        with self.assertRaises(ValueError):
            nr.nonlinear_odds_ratio_ceiling(1.0, -0.1)
        with self.assertRaises(ValueError):
            nr.min_cycle_affinity_for_odds_ratio(0.0, 2.0)
        with self.assertRaises(ValueError):
            nr.min_cycle_affinity_for_odds_ratio(2.0, 0.5)
        with self.assertRaises(ValueError):
            nr.multi_edge_ceilings([1.0], [1.0, 2.0])
        with self.assertRaises(ValueError):
            nr.ring_steady_weights([1], [1])
        with self.assertRaises(ValueError):
            nr.ring_edge_partition([1, 2], [1, 1], set())
        with self.assertRaises(ValueError):
            nr.ring_edge_partition([1, 2], [1, 1], {0, 1})


if __name__ == "__main__":
    unittest.main()
