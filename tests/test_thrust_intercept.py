"""Tests for underactuated thrust-vectoring Pareto envelopes, attitude lag, and ceiling suction."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.thrust_intercept import (
    ceiling_escape_feasible,
    coupled_lateral_accel_ceiling,
    required_hover_sprint_twr,
    slew_blind_miss_inflation,
    tilted_axial_inflow_positive,
)


class ThrustInterceptTests(unittest.TestCase):
    def test_thrust_tilt_pareto_and_hover_sprint_twr(self) -> None:
        c0, k0, m0 = coupled_lateral_accel_ceiling(9.81, 25.0, 0.0, math.radians(45.0))
        c1, k1, m1 = coupled_lateral_accel_ceiling(9.81, 25.0, 5.0, math.radians(45.0))
        self.assertGreater(c0, c1)  # higher climb shrinks thrust-circle authority
        self.assertAlmostEqual(k0, 9.81, places=9)
        self.assertAlmostEqual(m0, min(c0, k0), places=12)
        self.assertAlmostEqual(m1, min(c1, k1), places=12)

        twr = required_hover_sprint_twr(10.0, 10.0)
        self.assertAlmostEqual(twr, math.sqrt(2.0), places=12)

    def test_slew_miss_ceiling_suction_and_inflow_cone(self) -> None:
        t_slew, d_miss = slew_blind_miss_inflation(
            Fraction(1, 2), Fraction(10), Fraction(1, 50), Fraction(20)
        )
        self.assertEqual(t_slew, Fraction(1, 10))
        self.assertEqual(
            d_miss,
            Fraction(20) * Fraction(1, 50) * Fraction(1, 10) + Fraction(10) * Fraction(1, 100),
        )

        # Far from ceiling -> escape positive; flush at ceiling with strong suction -> jammed
        margin_far, ok_far = ceiling_escape_feasible(
            Fraction(2), Fraction(5), Fraction(1), Fraction(1, 2)
        )
        self.assertTrue(ok_far)
        self.assertGreater(margin_far, 0)
        margin_close, ok_close = ceiling_escape_feasible(
            Fraction(2), Fraction(0), Fraction(1), Fraction(1, 2)
        )
        self.assertFalse(ok_close)
        self.assertLess(margin_close, 0)

        v_pos, ok_pos = tilted_axial_inflow_positive(1.0, 1.0, math.radians(30.0))
        self.assertTrue(ok_pos)
        self.assertGreater(v_pos, 0.0)
        v_neg, ok_neg = tilted_axial_inflow_positive(-3.0, 1.0, math.radians(30.0))
        self.assertFalse(ok_neg)
        self.assertLess(v_neg, 0.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            coupled_lateral_accel_ceiling(9.81, 9.0, 0.0, 0.5)
        with self.assertRaises(ValueError):
            slew_blind_miss_inflation(Fraction(0), Fraction(5), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            required_hover_sprint_twr(0.0, 1.0)
        with self.assertRaises(ValueError):
            ceiling_escape_feasible(Fraction(1), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            tilted_axial_inflow_positive(1.0, 1.0, math.pi / 2.0)


if __name__ == "__main__":
    unittest.main()
