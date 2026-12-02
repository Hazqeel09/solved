"""Tests for multi-target Hungarian assignment margins, spectral disambiguation, and occlusion."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.assign_occlusion import (
    gaussian_swap_chernoff_margin,
    hungarian_two_track_costs,
    joint_spectral_mahalanobis,
    max_safe_occlusion_steps,
    should_continue_blind_occlusion,
)


class AssignOcclusionTests(unittest.TestCase):
    def test_hungarian_margin_and_sharp_tie(self) -> None:
        # Separation 5 > 2 * 2 -> strict true-assignment dominance
        c_true, c_swap = hungarian_two_track_costs(
            [Fraction(0), Fraction(0)],
            [Fraction(5), Fraction(0)],
            [Fraction(2), Fraction(0)],
            [Fraction(3), Fraction(0)],
        )
        self.assertLess(c_true, c_swap)

        # Sharp tie at separation 2 * r = 4
        c_true_tie, c_swap_tie = hungarian_two_track_costs(
            [Fraction(0)], [Fraction(4)], [Fraction(2)], [Fraction(2)]
        )
        self.assertEqual(c_true_tie, c_swap_tie)

    def test_chernoff_spectral_disambiguation_and_occlusion_horizon(self) -> None:
        m = gaussian_swap_chernoff_margin(0.005)
        self.assertAlmostEqual(0.5 * math.exp(-(m * m) / 8.0), 0.005, places=12)

        # At collision (spatial_sep = 0), orthogonal spectral feature preserves margin
        d_col = joint_spectral_mahalanobis(0.0, 1.0, 150.0, 15.0)
        self.assertAlmostEqual(d_col, 10.0, places=12)
        d_far = joint_spectral_mahalanobis(3.0, 1.0, 150.0, 15.0)
        self.assertGreater(d_far, d_col)

        real_lim, k_max = max_safe_occlusion_steps(
            Fraction(1), Fraction(2), Fraction(10), Fraction(2)
        )
        # (10/2)^2 - 1 = 24 -> 24 / 2 = 12
        self.assertEqual(real_lim, Fraction(12))
        self.assertEqual(k_max, 12)
        self.assertTrue(should_continue_blind_occlusion(12, k_max))
        self.assertFalse(should_continue_blind_occlusion(13, k_max))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            hungarian_two_track_costs([], [], [], [])
        with self.assertRaises(ValueError):
            gaussian_swap_chernoff_margin(0.6)
        with self.assertRaises(ValueError):
            joint_spectral_mahalanobis(1.0, 0.0, 1.0, 1.0)
        with self.assertRaises(ValueError):
            max_safe_occlusion_steps(Fraction(1), Fraction(0), Fraction(5), Fraction(1))
        with self.assertRaises(ValueError):
            should_continue_blind_occlusion(-1, 5)


if __name__ == "__main__":
    unittest.main()
