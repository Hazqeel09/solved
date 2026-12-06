"""Exact unit tests for discrete-time Thermodynamic Uncertainty Relations (Entry 17)."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.discrete_tur import (
    eval_discrete_tur_exact,
    multi_channel_orthogonal_cert,
    optimal_tanh_current,
    solve_tight_tur_u0,
)


class DiscreteTURTests(unittest.TestCase):
    def test_continuous_tur_counterexample_all_regimes(self) -> None:
        # Rational witness p = 9/10 strictly violates continuous-time TUR >= 2 and even < 1
        res = eval_discrete_tur_exact(
            [Fraction(9, 10), Fraction(1, 10)],
            [1, 0],
            [Fraction(1), Fraction(-1)],
        )
        self.assertEqual(res.mean_j, Fraction(4, 5))
        self.assertEqual(res.var_j, Fraction(9, 25))
        self.assertEqual(res.half_triangular, Fraction(16, 25))
        self.assertLess(res.continuous_tur_product, 1.0)
        self.assertLess(res.continuous_tur_product, 2.0)

        # Every p in (1/2, 1) violates continuous-time TUR >= 2 and matches 4u / sinh(2u)
        for num, den in [(51, 100), (3, 4), (9, 10), (99, 100)]:
            p = Fraction(num, den)
            r = eval_discrete_tur_exact([p, 1 - p], [1, 0], [Fraction(1), Fraction(-1)])
            u = 0.5 * math.log(float(p / (1 - p)))
            self.assertAlmostEqual(
                r.continuous_tur_product, 4.0 * u / math.sinh(2.0 * u), places=12
            )
            self.assertLess(r.continuous_tur_product, 2.0)

    def test_triangular_discrimination_and_optimal_current(self) -> None:
        # 4-state non-uniform trajectory space (2 time-reversal pairs)
        probs = [Fraction(4, 10), Fraction(1, 10), Fraction(3, 10), Fraction(2, 10)]
        inv = [1, 0, 3, 2]
        j_sub = [Fraction(2), Fraction(-2), Fraction(1), Fraction(-1)]
        r_sub = eval_discrete_tur_exact(probs, inv, j_sub)
        self.assertLessEqual(r_sub.mean_j**2, r_sub.half_triangular * r_sub.second_moment)
        self.assertLessEqual(float(r_sub.half_triangular), r_sub.entropy_prod / 2.0)

        # Optimal hyperbolic-tangent current J*(w) = (P(w) - P(tau w)) / (P(w) + P(tau w)) saturates exactly
        j_opt = optimal_tanh_current(probs, inv)
        r_opt = eval_discrete_tur_exact(probs, inv, j_opt)
        self.assertEqual(r_opt.mean_j, r_opt.half_triangular)
        self.assertEqual(r_opt.second_moment, r_opt.half_triangular)
        self.assertEqual(r_opt.mean_j**2, r_opt.half_triangular * r_opt.second_moment)

    def test_tight_fluctuation_and_exponential_tur_hierarchy(self) -> None:
        probs = [Fraction(45, 100), Fraction(5, 100), Fraction(35, 100), Fraction(15, 100)]
        inv = [1, 0, 3, 2]
        j_opt = optimal_tanh_current(probs, inv)
        r = eval_discrete_tur_exact(probs, inv, j_opt)
        assert r.snr_sq is not None
        u0 = solve_tight_tur_u0(r.entropy_prod)
        # Hierarchy: SNR^2 / (1 + SNR^2) <= (1/2) Delta <= tanh^2(u0)
        self.assertLessEqual(float(r.half_triangular), math.tanh(u0) ** 2 + 1e-12)
        # SNR^2 <= sinh^2(u0) <= (exp(Sigma) - 1) / 2
        self.assertLessEqual(float(r.snr_sq), math.sinh(u0) ** 2 + 1e-12)
        self.assertLessEqual(math.sinh(u0) ** 2, 0.5 * (math.exp(r.entropy_prod) - 1.0) + 1e-12)
        # Minimum dissipation law: ln(1 + 2 SNR^2) <= Sigma
        self.assertLessEqual(math.log(1.0 + 2.0 * float(r.snr_sq)), r.entropy_prod + 1e-12)

    def test_multi_current_orthogonal_saturation_and_inverse_k_minus_1_ceiling(self) -> None:
        # For k = 2, 3, 5 disjoint orthogonal channels, even at extreme bias p = 999/1000,
        # SNR^2 approaches 1/(k-1) from strictly below and NEVER reaches 1/(k-1)!
        for k in [2, 3, 5]:
            snr_sq, snr_sum, half_tri = multi_channel_orthogonal_cert(k, Fraction(999, 1000))
            self.assertEqual(snr_sum, half_tri)
            self.assertLess(half_tri, 1)
            self.assertLess(snr_sq, Fraction(1, k - 1))
            # Close to the ceiling 1/(k-1) as p -> 1
            self.assertGreater(snr_sq, Fraction(1, k - 1) - Fraction(1, 100))

    def test_multi_channel_closed_form_and_limit(self) -> None:
        # exact closed form SNR^2 = r / (k - r), r = (2p-1)^2 (matches Lean channel family)
        for k in [2, 3, 4, 7]:
            prev = Fraction(0)
            for num, den in [(3, 4), (9, 10), (99, 100), (9999, 10000)]:
                p = Fraction(num, den)
                r = (2 * p - 1) ** 2
                snr_sq, snr_sum, half_tri = multi_channel_orthogonal_cert(k, p)
                self.assertEqual(snr_sq, r / (k - r))
                self.assertEqual(snr_sum, k * r / k)  # sum_a mu^2/M2 = k * (r/k) = r
                self.assertGreater(snr_sq, prev)  # increasing in p
                self.assertLess(snr_sq, Fraction(1, k - 1))
                prev = snr_sq
            # gap to the ceiling is k(1-r)/((k-1)(k-r)) -> 0
            self.assertLess(Fraction(1, k - 1) - prev, Fraction(1, 1000))

    def test_k_equals_one_has_no_ceiling(self) -> None:
        # a single channel: SNR^2 = r / (1 - r) is unbounded as p -> 1 (the 1/(k-1) ceiling is k >= 2)
        snr_sq, _, _ = multi_channel_orthogonal_cert(1, Fraction(9999, 10000))
        self.assertGreater(snr_sq, 1000)

    def test_random_ensembles_inequalities_bruteforce(self) -> None:
        """Random finite ensembles with involution: check 17.2-17.5 and the Bessel ceiling."""
        rng = random.Random(1717)
        for _ in range(60):
            pairs = rng.randint(1, 4)
            n = 2 * pairs
            raw = [rng.randint(1, 12) for _ in range(n)]
            probs = [Fraction(v, sum(raw)) for v in raw]
            inv = []
            for c in range(pairs):
                inv.extend([2 * c + 1, 2 * c])
            # random antisymmetric current
            vals = [Fraction(rng.randint(-6, 6)) for _ in range(pairs)]
            j = []
            for v in vals:
                j.extend([v, -v])
            r = eval_discrete_tur_exact(probs, inv, j)
            self.assertLessEqual(r.mean_j**2, r.half_triangular * r.second_moment)
            self.assertLessEqual(float(r.half_triangular), r.entropy_prod / 2 + 1e-12)
            u0 = solve_tight_tur_u0(r.entropy_prod)
            self.assertLessEqual(float(r.half_triangular), math.tanh(u0) ** 2 + 1e-9)
            if r.var_j > 0:
                snr = float(r.snr_sq)
                self.assertLessEqual(snr, math.sinh(u0) ** 2 + 1e-9)
                self.assertLessEqual(snr, 0.5 * (math.exp(r.entropy_prod) - 1) + 1e-9)
            # Bessel: orthogonalize two random currents under mu_sym, check precision sum
            if pairs >= 2:
                sym = [(probs[2 * c] + probs[2 * c + 1]) / 2 for c in range(pairs)]
                a = [Fraction(rng.randint(-5, 5)) for _ in range(pairs)]
                b = [Fraction(rng.randint(-5, 5)) for _ in range(pairs)]
                if all(x == 0 for x in a):
                    continue
                aa = sum(2 * sym[c] * a[c] * a[c] for c in range(pairs))
                ab = sum(2 * sym[c] * a[c] * b[c] for c in range(pairs))
                b = [b[c] - ab / aa * a[c] for c in range(pairs)]
                if all(x == 0 for x in b):
                    continue
                total = Fraction(0)
                for cur in (a, b):
                    jj = []
                    for v in cur:
                        jj.extend([v, -v])
                    rr = eval_discrete_tur_exact(probs, inv, jj)
                    total += rr.mean_j**2 / rr.second_moment
                self.assertLessEqual(total, r.half_triangular)
                self.assertLess(r.half_triangular, 1)

    def test_equilibrium_and_boundary(self) -> None:
        # p = 1/2: equilibrium, mean current 0, entropy production 0
        r = eval_discrete_tur_exact(
            [Fraction(1, 2), Fraction(1, 2)], [1, 0], [Fraction(1), Fraction(-1)]
        )
        self.assertEqual(r.mean_j, 0)
        self.assertEqual(r.half_triangular, 0)
        self.assertAlmostEqual(r.entropy_prod, 0.0, places=15)
        self.assertEqual(solve_tight_tur_u0(0.0), 0.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            eval_discrete_tur_exact(
                [Fraction(1, 2), Fraction(1, 3)], [1, 0], [Fraction(1), Fraction(-1)]
            )
        with self.assertRaises(ValueError):
            eval_discrete_tur_exact(
                [Fraction(1, 2), Fraction(1, 2)], [0, 0], [Fraction(1), Fraction(-1)]
            )
        with self.assertRaises(ValueError):
            eval_discrete_tur_exact(
                [Fraction(1, 2), Fraction(1, 2)], [1, 0], [Fraction(1), Fraction(1)]
            )
        with self.assertRaises(ValueError):
            multi_channel_orthogonal_cert(0, Fraction(3, 4))
        with self.assertRaises(ValueError):
            multi_channel_orthogonal_cert(2, Fraction(1, 2))
        with self.assertRaises(ValueError):
            solve_tight_tur_u0(-0.1)


if __name__ == "__main__":
    unittest.main()
