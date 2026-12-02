"""Tests for shared-frame stereo triangulation, common-mode cancellation, and log-contrast floors."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.stereo_bounds import (
    common_mode_relative_bound,
    max_baseline_for_sweet_spot,
    min_baseline_for_depth_box,
    stereo_depth_error_envelope,
    subpixel_log_contrast_thresholds,
)


class StereoBoundsTests(unittest.TestCase):
    def test_triangulation_envelope_and_anisotropy(self) -> None:
        f = Fraction(800)
        b = Fraction(2, 10)  # 0.2 m
        d = Fraction(80)  # z = 2.0 m
        sigma_d = Fraction(1, 2)
        z, worst_err, aniso = stereo_depth_error_envelope(f, b, d, sigma_d)
        self.assertEqual(z, Fraction(2))
        self.assertEqual(aniso, Fraction(10))
        # Exact worst case at delta_d = -sigma_d attains worst_err identically
        actual_neg = abs((f * b) / (d - sigma_d) - z)
        actual_pos = abs((f * b) / (d + sigma_d) - z)
        self.assertEqual(actual_neg, worst_err)
        self.assertLess(actual_pos, worst_err)

    def test_common_mode_cancellation_vanishes_as_points_merge(self) -> None:
        p1 = [Fraction(1), Fraction(2), Fraction(3)]
        p2_far = [Fraction(2), Fraction(2), Fraction(3)]
        p2_near = [Fraction(101, 100), Fraction(2), Fraction(3)]
        zero_noise = [Fraction(0), Fraction(0), Fraction(0)]
        _, err_far = common_mode_relative_bound(
            Fraction(1, 100), Fraction(1, 50), p1, p2_far, zero_noise, zero_noise
        )
        _, err_near = common_mode_relative_bound(
            Fraction(1, 100), Fraction(1, 50), p1, p2_near, zero_noise, zero_noise
        )
        _, err_same = common_mode_relative_bound(
            Fraction(1, 100), Fraction(1, 50), p1, p1, zero_noise, zero_noise
        )
        self.assertEqual(err_same, 0.0)
        self.assertAlmostEqual(err_near / err_far, 0.01, places=12)

    def test_subpixel_dark_impossibility_vs_bright_feasibility(self) -> None:
        theta = 0.25  # 1 - exp(-0.25) ~ 0.2212
        # Small sub-pixel area fraction eta = 0.10 < 0.2212 -> dark target impossible!
        min_bright, _, dark_ok = subpixel_log_contrast_thresholds(0.10, theta)
        self.assertFalse(dark_ok)
        self.assertAlmostEqual(math.log(1.0 - 0.10 + 0.10 * min_bright), theta, places=12)

        # Larger area fraction eta = 0.50 -> both bright and dark feasible
        min_b2, max_d2, dark_ok2 = subpixel_log_contrast_thresholds(0.50, theta)
        self.assertTrue(dark_ok2)
        self.assertAlmostEqual(math.log(1.0 - 0.50 + 0.50 * min_b2), theta, places=12)
        self.assertAlmostEqual(-math.log(1.0 - 0.50 + 0.50 * max_d2), theta, places=12)

    def test_baseline_window_bounds(self) -> None:
        b_min = min_baseline_for_depth_box(
            z_max=Fraction(2), sigma_d=Fraction(1, 5), focal=Fraction(800), eps_z=Fraction(2, 1000)
        )
        b_max = max_baseline_for_sweet_spot(
            d_max=Fraction(256),
            eps_z=Fraction(2, 1000),
            focal=Fraction(800),
            sigma_d=Fraction(1, 5),
        )
        self.assertEqual(b_min, Fraction(1, 2))
        self.assertLess(b_min, b_max)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            stereo_depth_error_envelope(Fraction(800), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            subpixel_log_contrast_thresholds(0.0, 0.2)


if __name__ == "__main__":
    unittest.main()
