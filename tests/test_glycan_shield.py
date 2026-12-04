"""Tests for SASA probe area inflation, glycan solid-angle occlusion, and steric cleft walls."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.glycan_shield import (
    cleft_probe_accessible,
    glycan_cone_solid_angle,
    probe_area_inflation_factor,
    residual_unshielded_area_floor,
)


class GlycanShieldTests(unittest.TestCase):
    def test_probe_inflation_solid_angle_and_cleft(self) -> None:
        self.assertEqual(probe_area_inflation_factor(Fraction(2), Fraction(1)), Fraction(9, 4))
        omega, frac = glycan_cone_solid_angle(math.pi / 2.0)
        self.assertAlmostEqual(omega, 2.0 * math.pi, places=12)
        self.assertAlmostEqual(frac, 0.5, places=12)

        self.assertEqual(
            residual_unshielded_area_floor(Fraction(100), [Fraction(20), Fraction(35)]),
            Fraction(45),
        )
        self.assertTrue(
            cleft_probe_accessible(Fraction(10), Fraction(2), Fraction(3), Fraction(5, 2))
        )
        self.assertFalse(
            cleft_probe_accessible(Fraction(9), Fraction(2), Fraction(3), Fraction(5, 2))
        )

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            probe_area_inflation_factor(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            glycan_cone_solid_angle(0.0)
        with self.assertRaises(ValueError):
            residual_unshielded_area_floor(Fraction(10), [Fraction(-1)])
        with self.assertRaises(ValueError):
            cleft_probe_accessible(Fraction(5), Fraction(0), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
