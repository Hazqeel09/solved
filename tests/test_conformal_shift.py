"""Exact unit tests for weighted conformal prediction under covariate shift (Entry 20)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.conformal_shift import (
    evaluate_wcp_exact,
    misspecified_wcp_bounds,
    normalize_weights,
)


class ConformalShiftTests(unittest.TestCase):
    def test_exchangeable_and_weighted_coverage_sandwich(self) -> None:
        # Exchangeable uniform weights on n + 1 = 10 distinct scores, alpha = 1/5
        probs = [Fraction(1, 10)] * 10
        scores = [Fraction(i) for i in range(10)]
        alpha = Fraction(1, 5)
        rep = evaluate_wcp_exact(probs, scores, alpha)
        self.assertGreaterEqual(rep.coverage, 1 - alpha)
        self.assertLess(rep.coverage, 1 - alpha + Fraction(1, 10))
        self.assertEqual(rep.kish_ess, Fraction(10))
        self.assertEqual(rep.chi2_from_unif, Fraction(0))

        # Non-uniform shifted weights: distinct scores satisfy 1 - alpha <= cov < 1 - alpha + p_max
        shifted = normalize_weights(
            [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(10)]
        )
        scores5 = [Fraction(10), Fraction(30), Fraction(20), Fraction(50), Fraction(40)]
        rep_s = evaluate_wcp_exact(shifted, scores5, Fraction(1, 5))
        self.assertGreaterEqual(rep_s.coverage, Fraction(4, 5))
        self.assertLess(rep_s.coverage, Fraction(4, 5) + rep_s.p_max)
        # Exact Kish-chi2 identity: n_eff = (n + 1) / (1 + chi2)
        self.assertEqual(rep_s.kish_ess, Fraction(5) / (1 + rep_s.chi2_from_unif))

    def test_kish_ess_triviality_mass_lower_bound_and_sufficiency(self) -> None:
        # Heavy covariate shift: one dominant weight p_0 = 1/2, five small weights 1/10 each.
        # sum p_i^2 = 1/4 + 5/100 = 3/10 -> n_eff = 10/3 < 1/alpha = 10 (at alpha = 1/10).
        probs = [Fraction(1, 2)] + [Fraction(1, 10)] * 5
        scores = [Fraction(i) for i in range(6)]
        alpha = Fraction(1, 10)
        rep = evaluate_wcp_exact(probs, scores, alpha)
        self.assertEqual(rep.kish_ess, Fraction(10, 3))
        # Peak-weight sandwich: 1 / n_eff <= p_max <= 1 / sqrt(n_eff)
        self.assertLessEqual(Fraction(1, 1) / rep.kish_ess, rep.p_max)
        self.assertLessEqual(float(rep.p_max), 1.0 / math.sqrt(float(rep.kish_ess)))
        # Exact triviality-mass lower bound: (1 - alpha * n_eff) / ((1 - alpha) * n_eff) = 2/9
        self.assertEqual(rep.trivial_mass_floor, Fraction(2, 9))
        self.assertEqual(rep.trivial_mass, Fraction(1, 2))
        self.assertGreaterEqual(rep.trivial_mass, rep.trivial_mass_floor)

        # Quadratic sufficiency: n_eff >= 1 / alpha^2 guarantees zero trivial indices
        probs_big = [Fraction(1, 25)] * 25
        rep_big = evaluate_wcp_exact(probs_big, [Fraction(i) for i in range(25)], Fraction(1, 5))
        self.assertEqual(rep_big.kish_ess, Fraction(25))
        self.assertEqual(rep_big.trivial_mass, Fraction(0))
        self.assertLessEqual(rep_big.p_max, Fraction(1, 5))

    def test_weight_misspecification_tv_pinsker_and_bh_floors(self) -> None:
        p_true = normalize_weights(
            [Fraction(1), Fraction(1), Fraction(2), Fraction(6), Fraction(10)]
        )
        p_hat = normalize_weights([Fraction(2), Fraction(2), Fraction(3), Fraction(5), Fraction(8)])
        scores = [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)]
        alpha = Fraction(1, 5)
        cov, tv_floor, pinsker_floor, bh_floor = misspecified_wcp_bounds(
            p_true, p_hat, scores, alpha
        )
        self.assertGreaterEqual(cov, tv_floor)
        self.assertGreaterEqual(float(cov), pinsker_floor)
        self.assertGreaterEqual(float(cov), bh_floor)
        # TV floor dominates both Pinsker and Bretagnolle-Huber
        self.assertGreaterEqual(float(tv_floor), pinsker_floor - 1e-12)
        self.assertGreaterEqual(float(tv_floor), bh_floor - 1e-12)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            normalize_weights([Fraction(1), Fraction(0)])
        with self.assertRaises(ValueError):
            evaluate_wcp_exact(
                [Fraction(1, 2), Fraction(1, 3)], [Fraction(1), Fraction(2)], Fraction(1, 5)
            )
        with self.assertRaises(ValueError):
            evaluate_wcp_exact([Fraction(1)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            misspecified_wcp_bounds([Fraction(1)], [Fraction(0)], [Fraction(1)], Fraction(1, 5))


if __name__ == "__main__":
    unittest.main()
