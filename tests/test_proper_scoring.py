"""Tests for strictly proper scoring rules, Brier calibration decomposition, and ECE sandwiches."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.proper_scoring import (
    binary_cross_entropy,
    brier_calibration_decomp,
    ece_and_cal2,
    eps_clip_bounds,
)


class ProperScoringTests(unittest.TestCase):
    def test_brier_decomp_and_ece_sandwich(self) -> None:
        w = [Fraction(1, 4), Fraction(3, 4)]
        q = [Fraction(1, 5), Fraction(4, 5)]
        p = [Fraction(3, 10), Fraction(7, 10)]
        tot, ref, cal = brier_calibration_decomp(w, q, p)
        self.assertEqual(tot, ref + cal)
        self.assertGreater(cal, 0)

        ece, cal2 = ece_and_cal2(w, [Fraction(1, 10), Fraction(1, 10)])
        self.assertEqual(ece, Fraction(1, 10))
        self.assertEqual(cal2, Fraction(1, 100))
        self.assertLessEqual(ece * ece, cal2)
        self.assertLessEqual(cal2, ece)

        ece2, cal2_2 = ece_and_cal2([Fraction(1, 2), Fraction(1, 2)], [Fraction(0), Fraction(1, 2)])
        self.assertLess(ece2 * ece2, cal2_2)
        self.assertLess(cal2_2, ece2)

    def test_logloss_propriety_and_eps_clipping(self) -> None:
        h_opt = binary_cross_entropy(0.3, 0.3)
        self.assertLess(h_opt, binary_cross_entropy(0.3, 0.4))
        self.assertLess(h_opt, binary_cross_entropy(0.3, 0.2))

        cap, regret, ub = eps_clip_bounds(1e-3)
        self.assertGreater(cap, 6.9)
        self.assertLessEqual(regret, ub)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            brier_calibration_decomp([], [], [])
        with self.assertRaises(ValueError):
            binary_cross_entropy(0.0, 0.5)
        with self.assertRaises(ValueError):
            eps_clip_bounds(0.5)
        with self.assertRaises(ValueError):
            ece_and_cal2([Fraction(1, 2)], [Fraction(1, 2)])


if __name__ == "__main__":
    unittest.main()
