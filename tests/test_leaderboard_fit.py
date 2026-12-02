"""Tests for CV vs. public leaderboard blending, shake-up variance, and adaptive probing limits."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.leaderboard_fit import (
    adaptive_probe_bias_ceiling,
    ladder_max_updates,
    oof_leakage_bias,
    optimal_cv_pub_blend,
    public_private_shakeup_variance,
)


class LeaderboardFitTests(unittest.TestCase):
    def test_cv_pub_blend_and_shakeup_floor(self) -> None:
        w_star, v_star = optimal_cv_pub_blend(Fraction(1), Fraction(4000), Fraction(1000))
        self.assertEqual(w_star, Fraction(4, 5))
        self.assertEqual(v_star, Fraction(1, 5000))
        self.assertLess(v_star, Fraction(1, 4000))
        self.assertLess(v_star, Fraction(1, 1000))

        v_diff, floor = public_private_shakeup_variance(Fraction(1), Fraction(300), Fraction(700))
        self.assertEqual(v_diff, Fraction(1, 210))
        self.assertEqual(floor, Fraction(4, 1000))
        self.assertGreater(v_diff, floor)
        v_eq, floor_eq = public_private_shakeup_variance(Fraction(1), Fraction(500), Fraction(500))
        self.assertEqual(v_eq, floor_eq)

    def test_adaptive_probing_leakage_and_ladder_budget(self) -> None:
        b1 = adaptive_probe_bias_ceiling(1.0, 1000.0, 10.0)
        b2 = adaptive_probe_bias_ceiling(1.0, 1000.0, 1000.0)
        self.assertLess(b1, b2)
        self.assertAlmostEqual(b1, math.sqrt(2.0 * math.log(10.0) / 1000.0), places=12)

        self.assertEqual(
            oof_leakage_bias(Fraction(1, 10), Fraction(1, 2), Fraction(1, 10)), Fraction(1, 25)
        )
        self.assertEqual(ladder_max_updates(Fraction(1), Fraction(1, 100)), 100)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            optimal_cv_pub_blend(Fraction(0), Fraction(10), Fraction(10))
        with self.assertRaises(ValueError):
            public_private_shakeup_variance(Fraction(1), Fraction(0), Fraction(10))
        with self.assertRaises(ValueError):
            adaptive_probe_bias_ceiling(1.0, 100.0, 0.5)
        with self.assertRaises(ValueError):
            oof_leakage_bias(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            ladder_max_updates(Fraction(1), Fraction(0))


if __name__ == "__main__":
    unittest.main()
