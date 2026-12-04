"""Unit tests for solved.online_convex."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.online_convex import (
    adagrad_telescoping_sum,
    ogd_optimal_bound,
    strong_convex_step_residual,
)


class OnlineConvexTests(unittest.TestCase):
    def test_ogd_adagrad_and_strong_convex(self) -> None:
        eta_s, reg_s = ogd_optimal_bound(2.0, 3.0, 16)
        self.assertAlmostEqual(eta_s, 1.0 / 6.0, places=14)
        self.assertAlmostEqual(reg_s, 24.0, places=14)
        for eta in (0.05, 0.1, 0.5):
            val = 4.0 / (2.0 * eta) + 0.5 * eta * 16.0 * 9.0
            self.assertGreater(val, reg_s)

        lhs, rhs = adagrad_telescoping_sum([1.0, 4.0, 0.5, 9.0, 2.0], init_s0=0.25)
        self.assertLessEqual(lhs, rhs + 1e-12)

        for t in (1, 2, 7, 25):
            self.assertEqual(strong_convex_step_residual(Fraction(3, 5), t), Fraction(0))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ogd_optimal_bound(0.0, 1.0, 10)
        with self.assertRaises(ValueError):
            adagrad_telescoping_sum([])
        with self.assertRaises(ValueError):
            strong_convex_step_residual(Fraction(1), 0)


if __name__ == "__main__":
    unittest.main()
