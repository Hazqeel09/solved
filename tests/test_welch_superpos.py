"""Tests for Welch coherence bounds, simplex tightness, and overcomplete dictionary capacity."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.welch_superpos import (
    gram_coherence_stats,
    max_features_under_coherence,
    welch_bound_sq,
)


class WelchSuperposTests(unittest.TestCase):
    def test_welch_bound_and_regular_simplex_attainment(self) -> None:
        # Four rational unit vectors in R^2
        vecs = [
            [Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1)],
            [Fraction(3, 5), Fraction(4, 5)],
            [Fraction(-4, 5), Fraction(3, 5)],
        ]
        off_sum, max_sq = gram_coherence_stats(vecs)
        wb = welch_bound_sq(2, 4)  # (4 - 2)/(2 * 3) = 1/3
        self.assertEqual(wb, Fraction(1, 3))
        self.assertGreaterEqual(off_sum, Fraction(4 * (4 - 2), 2))
        self.assertGreaterEqual(max_sq, wb)

        # Simplex exact attainment for n = d + 1
        for d in (2, 3, 5, 8):
            self.assertEqual(welch_bound_sq(d, d + 1), Fraction(1, d * d))
            self.assertEqual(max_features_under_coherence(d, Fraction(1, d * d)), Fraction(d + 1))

    def test_capacity_cap_and_validation(self) -> None:
        cap = max_features_under_coherence(4, Fraction(1, 8))
        # 4 * (7/8) / (1 - 1/2) = 7
        self.assertEqual(cap, Fraction(7))

        with self.assertRaises(ValueError):
            welch_bound_sq(0, 2)
        with self.assertRaises(ValueError):
            gram_coherence_stats([[Fraction(1)]])
        with self.assertRaises(ValueError):
            max_features_under_coherence(4, Fraction(1, 4))


if __name__ == "__main__":
    unittest.main()
