"""Tests for conical funnel docking capture, friction self-jamming, bounce, and magnetic basin."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.funnel_docking import (
    ballistic_drop_capture,
    funnel_sliding_margin,
    inelastic_rebound_height,
    magnetic_capture_radius_sq,
    min_nonjamming_funnel_depth,
)


class FunnelDockingTests(unittest.TestCase):
    def test_friction_jamming_and_depth_tradeoff(self) -> None:
        # mu = 0.5 -> critical angle arctan(2) ≈ 63.43 deg
        margin_ok, ok = funnel_sliding_margin(math.radians(45.0), 0.5)
        self.assertTrue(ok)
        self.assertGreater(margin_ok, 0.0)
        margin_jam, jam = funnel_sliding_margin(math.radians(70.0), 0.5)
        self.assertFalse(jam)
        self.assertLess(margin_jam, 0.0)

        self.assertEqual(min_nonjamming_funnel_depth(Fraction(6), Fraction(1, 2)), Fraction(3))

    def test_ballistic_capture_rebound_and_magnetic_basin(self) -> None:
        t_fall, r_land, captured = ballistic_drop_capture(9.81, 0.2, 0.0, 0.1, 0.02, 0.08)
        self.assertAlmostEqual(0.5 * 9.81 * t_fall * t_fall, 0.2, places=12)
        self.assertTrue(captured)
        self.assertLessEqual(r_land, 0.08)

        h_reb = inelastic_rebound_height(Fraction(1, 2), Fraction(1), Fraction(0), Fraction(10))
        self.assertEqual(h_reb, Fraction(1, 4))

        r_sq = magnetic_capture_radius_sq(Fraction(10), Fraction(1), Fraction(2))
        self.assertEqual(r_sq, Fraction(4))  # r_mag = 2

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            funnel_sliding_margin(0.0, 0.5)
        with self.assertRaises(ValueError):
            ballistic_drop_capture(0.0, 1.0, 0.0, 0.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            inelastic_rebound_height(Fraction(1), Fraction(1), Fraction(0), Fraction(10))
        with self.assertRaises(ValueError):
            magnetic_capture_radius_sq(Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            min_nonjamming_funnel_depth(Fraction(0), Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
