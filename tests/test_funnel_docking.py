"""Tests for conical funnel docking capture, friction self-jamming, bounce, and magnetic basin."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.funnel_docking import (
    ballistic_drop_capture,
    funnel_capture_radius,
    funnel_sliding_margin,
    inelastic_rebound_height,
    magnetic_capture_radius_sq,
    min_nonjamming_funnel_depth,
    reaches_throat,
    reaches_throat_bruteforce,
)


class FunnelDockingTests(unittest.TestCase):
    def test_friction_jamming_and_depth_tradeoff(self) -> None:
        # Float checks below are sanity checks, not certificates.
        # mu = 0.5 -> critical angle arctan(2) ≈ 63.43 deg
        margin_ok, ok = funnel_sliding_margin(math.radians(45.0), 0.5)
        self.assertTrue(ok)
        self.assertGreater(margin_ok, 0.0)
        margin_jam, jam = funnel_sliding_margin(math.radians(70.0), 0.5)
        self.assertFalse(jam)
        self.assertLess(margin_jam, 0.0)

        self.assertEqual(min_nonjamming_funnel_depth(Fraction(6), Fraction(1, 2)), Fraction(3))

    def test_ballistic_capture_rebound_and_magnetic_basin(self) -> None:
        # Float checks below are sanity checks, not certificates.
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


class FunnelCaptureRegionTests(unittest.TestCase):
    """Reachability of the throat under constant down-slope acceleration (Lean theorems 6-8)."""

    def test_closed_form_against_time_grid_simulation(self) -> None:
        rng = random.Random(5)
        for _ in range(150):
            v0 = Fraction(rng.randint(0, 8), 2)
            a = Fraction(rng.randint(-8, 8), 4)
            length = Fraction(rng.randint(1, 20), 4)
            # avoid exact boundary in the grid comparison; boundary tested separately
            if a < 0 and v0 * v0 + 2 * a * length == 0:
                continue
            self.assertEqual(
                reaches_throat(v0, a, length),
                reaches_throat_bruteforce(v0, a, length, 400),
                (v0, a, length),
            )

    def test_boundary_attained_with_zero_arrival_speed(self) -> None:
        a, length = Fraction(-2), Fraction(9)
        v0 = Fraction(6)  # v0^2 = 36 = 2 |a| L
        self.assertTrue(reaches_throat(v0, a, length))
        self.assertEqual(v0 * (v0 / 2) + a * (v0 / 2) ** 2 / 2, length)  # t = v0/|a| = 3
        self.assertEqual(v0 + a * Fraction(3), 0)
        self.assertFalse(reaches_throat(Fraction(59, 10), a, length))
        self.assertTrue(reaches_throat_bruteforce(v0, a, length, 300))
        self.assertFalse(reaches_throat_bruteforce(Fraction(59, 10), a, length, 300))

    def test_rest_start_and_degenerate_cases(self) -> None:
        for a in (Fraction(-1), Fraction(0)):
            self.assertFalse(reaches_throat(Fraction(0), a, Fraction(1, 100)))
            self.assertFalse(reaches_throat_bruteforce(Fraction(0), a, Fraction(1, 100), 50))
        self.assertTrue(reaches_throat(Fraction(0), Fraction(1, 1000), Fraction(10**6)))
        self.assertTrue(reaches_throat(Fraction(1), Fraction(0), Fraction(10**6)))
        with self.assertRaises(ValueError):
            reaches_throat(Fraction(-1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            reaches_throat(Fraction(1), Fraction(1), Fraction(0))

    def test_capture_radius_matches_wall_geometry(self) -> None:
        # beta with sin = 4/5, cos = 3/5: cot = 3/4; mu = 1 > cot  -> jamming regime.
        sin_b, cos_b, mu, g, v0 = (
            Fraction(4, 5),
            Fraction(3, 5),
            Fraction(1),
            Fraction(10),
            Fraction(3),
        )
        acc = g * (cos_b - mu * sin_b)
        self.assertLess(acc, 0)
        rmax = funnel_capture_radius(g, cos_b / sin_b, mu, v0)
        self.assertEqual(rmax, Fraction(9, 5))  # 9 / (2*10*(1/4))
        # exact boundary r - rt = rmax is reached, anything beyond is not
        self.assertTrue(reaches_throat(v0, acc, rmax / sin_b))
        self.assertFalse(reaches_throat(v0, acc, (rmax + Fraction(1, 1000)) / sin_b))
        # non-jamming wall (mu = 1/2 < cot = 3/4 means tan = 4/3 < 2): everything is captured
        acc2 = g * (cos_b - Fraction(1, 2) * sin_b)
        self.assertGreater(acc2, 0)
        self.assertTrue(reaches_throat(Fraction(0), acc2, Fraction(10**4)))
        with self.assertRaises(ValueError):
            funnel_capture_radius(g, Fraction(3, 4), Fraction(1, 2), v0)


if __name__ == "__main__":
    unittest.main()
