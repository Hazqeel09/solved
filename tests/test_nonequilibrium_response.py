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

    def test_odds_ratio_reduction_formula_regression(self):
        """Proof reduction: x = b0/b1, y = a1/a0, z = x + u^2 y gives the odds ratio exactly.

        Regression for (a0, a1, b0, b1) = (1, 2, 3, 1), c = 4: the true ratio is 12/7.
        """
        a0, a1, b0, b1 = Fraction(1), Fraction(2), Fraction(3), Fraction(1)
        c = Fraction(4)
        self.assertEqual(nr.rank1_odds_ratio(a0, b0, a1, b1, 1, c), Fraction(12, 7))
        x, y = b0 / b1, a1 / a0
        u2 = c
        k = x * y
        z = x + u2 * y
        self.assertEqual((1 + u2 * k + z) / (u2 + k + z), Fraction(12, 7))
        rng = random.Random(77)
        for _ in range(50):
            a0, a1, b0, b1 = (Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(4))
            u2 = Fraction(rng.randint(1, 9), rng.randint(1, 4))
            x, y = b0 / b1, a1 / a0
            k, z = x * y, x + u2 * y
            self.assertEqual(
                nr.rank1_odds_ratio(a0, b0, a1, b1, 1, u2), (1 + u2 * k + z) / (u2 + k + z)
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


def _nullspace_stationary(rates: list[list[Fraction]]) -> list[Fraction]:
    """Exact stationary distribution of the generator with ``rates[i][j]`` = rate i -> j.

    Solves ``pi Q = 0, sum(pi) = 1`` by Gauss-Jordan elimination over the rationals, with no use
    of spanning-tree formulas (independent oracle for the Kirchhoff weights).
    """
    n = len(rates)
    # Unknown pi (row vector). Equation j: sum_i pi_i Q_ij = 0, with Q_ij = rates[i][j] (i != j)
    # and Q_jj = -sum_k rates[j][k]. Replace the last equation with the normalisation.
    rows = []
    for j in range(n):
        row = []
        for i in range(n):
            if i == j:
                row.append(-sum((rates[i][k] for k in range(n) if k != i), Fraction(0)))
            else:
                row.append(rates[i][j])
        rows.append(row + [Fraction(0)])
    rows[-1] = [Fraction(1)] * n + [Fraction(1)]
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        scale = rows[col][col]
        rows[col] = [v / scale for v in rows[col]]
        for r in range(n):
            if r != col and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[col])]
    return [rows[i][n] for i in range(n)]


def _ring_rates(kf: list[Fraction], kb: list[Fraction]) -> list[list[Fraction]]:
    n = len(kf)
    rates = [[Fraction(0)] * n for _ in range(n)]
    for r in range(n):
        rates[r][(r + 1) % n] += kf[r]
        rates[(r + 1) % n][r] += kb[r]
    return rates


def _determinant(m: list[list[Fraction]]) -> Fraction:
    m = [row[:] for row in m]
    n = len(m)
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if m[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            m[i], m[piv] = m[piv], m[i]
            det = -det
        det *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            for c in range(i, n):
                m[r][c] -= f * m[i][c]
    return det


def _kirchhoff_weights(rates: list[list[Fraction]]) -> list[Fraction]:
    """Matrix-tree theorem: weight of spanning trees directed towards each state."""
    n = len(rates)
    lap = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                lap[i][j] -= rates[i][j]
                lap[i][i] += rates[i][j]
    out = []
    for i in range(n):
        idx = [k for k in range(n) if k != i]
        out.append(_determinant([[lap[a][b] for b in idx] for a in idx]))
    return out


class GeneratorOracleTests(unittest.TestCase):
    """Oracles that solve the actual Markov generator, independent of the closed forms."""

    def test_ring_weights_equal_exact_generator_nullspace(self):
        rng = random.Random(5150)
        for n_states in (2, 3, 4, 5, 6):
            for _ in range(8):
                kf = [Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(n_states)]
                kb = [Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(n_states)]
                pi_solved = _nullspace_stationary(_ring_rates(kf, kb))
                self.assertEqual(pi_solved, nr.ring_steady_distribution(kf, kb))
                self.assertTrue(all(p > 0 for p in pi_solved))

    def test_end_to_end_ring_response_from_solved_generator(self):
        rng = random.Random(8086)
        for n_states in (2, 3, 4, 5):
            for _ in range(6):
                kf = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(n_states)]
                kb = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(n_states)]
                c = Fraction(rng.choice([4, 9, 16, 1, 25]), rng.choice([1, 4, 9]))
                kf_p = [c * kf[0], *kf[1:]]
                kb_p = [c * kb[0], *kb[1:]]
                pi = _nullspace_stationary(_ring_rates(kf, kb))
                pi_p = _nullspace_stationary(_ring_rates(kf_p, kb_p))
                ratio, _ = nr.ring_cycle_affinity(kf, kb)
                big_t = max(ratio, 1 / ratio)  # t^2 = exp(|F|)
                for mask in range(1, (1 << n_states) - 1):
                    subset = [v for v in range(n_states) if (mask >> v) & 1]
                    r = sum((pi[v] for v in subset), Fraction(0))
                    rp = sum((pi_p[v] for v in subset), Fraction(0))
                    # u^2 = max(c, 1/c) is a rational square here; u and t are enclosed by iv.
                    from mpmath import iv

                    u = iv.sqrt(iv.mpf(max(c, 1 / c).numerator) / max(c, 1 / c).denominator)
                    t = iv.sqrt(iv.mpf(big_t.numerator) / big_t.denominator)
                    ceil = ((1 + u * t) / (u + t)) ** 2
                    odds = (rp * (1 - r)) / (r * (1 - rp))
                    odds = max(odds, 1 / odds)
                    odds_iv = iv.mpf(odds.numerator) / odds.denominator
                    self.assertLessEqual(odds_iv.a, ceil.b)
                    shift_ceil = (u - 1) / (u + 1) * (t - 1) / (t + 1)
                    shift = abs(rp - r)
                    self.assertLessEqual(iv.mpf(shift.numerator) / shift.denominator, shift_ceil.b)

    def test_general_network_rank1_form_and_affinity_hypothesis_evidence(self):
        """Complete 4-state graphs: the rank-1 form is exact; the cross-ratio bound is evidence.

        The rank-1 (Mobius) form of ``r_A(s)`` under symmetric scaling of one edge is verified
        exactly. That the cross ratio ``a1 b0 / (a0 b1)`` is at most ``exp(F_max)`` (the largest
        directed-cycle affinity) is only checked on random instances; it is NOT proved here.
        """
        import itertools

        rng = random.Random(1618)
        n = 4
        cycles = [
            cyc
            for k in range(3, n + 1)
            for cyc in itertools.permutations(range(n), k)
            if cyc[0] == min(cyc)
        ]
        for _ in range(25):
            base = [
                [
                    Fraction(rng.randint(1, 30), rng.randint(1, 5)) if i != j else Fraction(0)
                    for j in range(n)
                ]
                for i in range(n)
            ]

            def scaled(s: Fraction) -> list[list[Fraction]]:
                rates = [row[:] for row in base]
                rates[0][1] = base[0][1] * s
                rates[1][0] = base[1][0] * s
                return rates

            w0 = _kirchhoff_weights(scaled(Fraction(0)))
            w1 = _kirchhoff_weights(scaled(Fraction(1)))
            subset = [v for v in range(n) if rng.random() < 0.5]
            if not subset or len(subset) == n:
                subset = [0, 2]
            comp = [v for v in range(n) if v not in subset]
            a0 = sum((w0[v] for v in subset), Fraction(0))
            b0 = sum((w0[v] for v in comp), Fraction(0))
            a1 = sum((w1[v] - w0[v] for v in subset), Fraction(0))
            b1 = sum((w1[v] - w0[v] for v in comp), Fraction(0))
            for s in (Fraction(1, 2), Fraction(1), Fraction(3), Fraction(7, 2)):
                pi = _nullspace_stationary(scaled(s))
                r_solved = sum((pi[v] for v in subset), Fraction(0))
                self.assertEqual(r_solved, nr.rank1_response(a0, b0, a1, b1, s))
            cross = (a1 * b0) / (a0 * b1)
            best = Fraction(1)
            for cyc in cycles:
                f = Fraction(1)
                for i in range(len(cyc)):
                    a, b = cyc[i], cyc[(i + 1) % len(cyc)]
                    f *= base[a][b] / base[b][a]
                best = max(best, f, 1 / f)
            self.assertLessEqual(max(cross, 1 / cross), best)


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
