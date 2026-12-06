"""Tests for shared-frame stereo triangulation, common-mode cancellation, and log-contrast floors."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.stereo_bounds import (
    common_mode_relative_bound,
    exact_min_baseline,
    max_baseline_for_sweet_spot,
    min_baseline_for_depth_box,
    signed_depth_error,
    stereo_depth_error_envelope,
    subpixel_log_contrast_thresholds,
    worst_case_depth_error,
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
        # float, non-certificate sanity check
        self.assertAlmostEqual(err_near / err_far, 0.01, places=12)

    def test_subpixel_dark_impossibility_vs_bright_feasibility(self) -> None:
        # float checks below are non-certificate sanity checks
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


class ExactStereoTests(unittest.TestCase):
    def test_worst_case_attained_by_grid_scan(self) -> None:
        f, b, d, s = Fraction(800), Fraction(1, 5), Fraction(80), Fraction(1, 2)
        grid = [-s + 2 * s * Fraction(k, 200) for k in range(201)]  # includes both endpoints
        errs = {dd: abs(signed_depth_error(f, b, d, dd)) for dd in grid}
        self.assertEqual(max(errs.values()), worst_case_depth_error(f, b, d, s))
        self.assertEqual(max(errs, key=errs.get), -s)  # attained at delta_d = -sigma_d
        self.assertLess(errs[s], errs[-s])  # opposite extreme is strictly smaller

    def test_signed_error_identity(self) -> None:
        f, b, d = Fraction(7), Fraction(3, 2), Fraction(5)
        z = f * b / d
        for dd in (Fraction(-4), Fraction(-1, 3), Fraction(0), Fraction(2), Fraction(9)):
            self.assertEqual(signed_depth_error(f, b, d, dd), -(z * z * dd) / (f * b + z * dd))

    def test_exact_min_baseline_is_threshold(self) -> None:
        f, s, eps = Fraction(500), Fraction(1, 2), Fraction(1, 10)
        zmin, zmax = Fraction(1), Fraction(5)
        b0 = exact_min_baseline(zmax, s, f, eps)

        def worst_over_depths(b: Fraction) -> Fraction:
            zs = [zmin + (zmax - zmin) * Fraction(k, 40) for k in range(41)]
            return max(worst_case_depth_error(f, b, f * b / z, s) for z in zs)

        self.assertEqual(worst_over_depths(b0), eps)  # tight exactly at the threshold
        self.assertLess(worst_over_depths(b0 * 2), eps)
        self.assertGreater(worst_over_depths(b0 * Fraction(99, 100)), eps)  # fails just below
        # the first-order baseline is strictly smaller, hence insufficient
        self.assertLess(min_baseline_for_depth_box(zmax, s, f, eps), b0)
        self.assertGreater(worst_over_depths(min_baseline_for_depth_box(zmax, s, f, eps)), eps)

    def test_invalid_inputs(self) -> None:
        with self.assertRaises(ValueError):
            signed_depth_error(Fraction(1), Fraction(1), Fraction(1), Fraction(-1))
        with self.assertRaises(ValueError):
            worst_case_depth_error(Fraction(1), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            exact_min_baseline(Fraction(0), Fraction(1), Fraction(1), Fraction(1))


class RandomizedStereoTests(unittest.TestCase):
    def test_random_scan_maximiser_and_envelope(self) -> None:
        # Seeded randomized check that no random admissible delta_d beats the envelope
        # and that the envelope is attained at -sigma (independent of the closed form).
        rng = random.Random(42)
        for _ in range(100):
            f = Fraction(rng.randint(1, 50), rng.randint(1, 5))
            b = Fraction(rng.randint(1, 20), rng.randint(1, 5))
            d = Fraction(rng.randint(5, 60), rng.randint(1, 3))
            s = d * Fraction(rng.randint(0, 9), 10)
            env = worst_case_depth_error(f, b, d, s)
            for _ in range(20):
                dd = s * Fraction(rng.randint(-100, 100), 100)
                self.assertLessEqual(abs(signed_depth_error(f, b, d, dd)), env)
            self.assertEqual(abs(signed_depth_error(f, b, d, -s)), env)

    def test_common_mode_against_actual_rotation(self) -> None:
        # Independent oracle: apply an actual rotation by angle theta (exact Pythagorean triple
        # 3/5, 4/5) plus scale, shared translation and noise; compare to the stated bound.
        c, s_ = Fraction(3, 5), Fraction(4, 5)
        c_r = 2 * math.sin(math.atan2(4, 3) / 2)  # |R u - u| <= c_r |u| (float, sanity only)
        rng = random.Random(9)
        for _ in range(100):
            p1 = [Fraction(rng.randint(-9, 9)), Fraction(rng.randint(-9, 9))]
            p2 = [Fraction(rng.randint(-9, 9)), Fraction(rng.randint(-9, 9))]
            e1 = [Fraction(rng.randint(-3, 3), 10) for _ in range(2)]
            e2 = [Fraction(rng.randint(-3, 3), 10) for _ in range(2)]
            t = [Fraction(rng.randint(-50, 50)), Fraction(rng.randint(-50, 50))]
            eps_s = Fraction(rng.randint(-5, 5), 100)

            def obs(p, e, t=t, eps_s=eps_s):
                rp = [c * p[0] - s_ * p[1], s_ * p[0] + c * p[1]]
                return [(1 + eps_s) * rp[i] + t[i] + e[i] for i in range(2)]

            a, b2 = obs(p1, e1), obs(p2, e2)
            err = math.hypot(*(float((a[i] - b2[i]) - (p1[i] - p2[i])) for i in range(2)))
            _, bound = common_mode_relative_bound(
                eps_s, Fraction(c_r).limit_denominator(10**9) + Fraction(1, 10**6), p1, p2, e1, e2
            )
            self.assertLessEqual(err, bound + 1e-9)  # float, non-certificate


if __name__ == "__main__":
    unittest.main()
