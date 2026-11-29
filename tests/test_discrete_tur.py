"""Exact unit tests for discrete-time Thermodynamic Uncertainty Relations (Entry 17)."""

from __future__ import annotations

import math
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
            # Close to the sharp ceiling 1/(k-1) as p -> 1
            self.assertGreater(snr_sq, Fraction(1, k - 1) - Fraction(1, 100))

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
