"""Unit tests for solved.acoustic_stealth."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.acoustic_stealth import (
    dipole_power_ratio,
    evasive_displacement,
    spherical_pressure,
    startle_horizon,
)


class AcousticStealthTests(unittest.TestCase):
    def test_pressure_horizon_stealth_and_dipole(self) -> None:
        p0, r0 = Fraction(2, 1), Fraction(1, 2)
        self.assertEqual(
            spherical_pressure(p0, r0, Fraction(4, 1)),
            spherical_pressure(p0, r0, Fraction(2, 1)) / 2,
        )
        rs = startle_horizon(p0, r0, Fraction(1, 5))
        self.assertEqual(rs, Fraction(5, 1))
        self.assertEqual(spherical_pressure(p0, r0, rs), Fraction(1, 5))

        # Stealth win: Rs/vc <= tr yields zero evasion
        self.assertEqual(
            evasive_displacement(Fraction(1, 5), Fraction(4, 1), Fraction(1, 10), Fraction(10, 1)),
            Fraction(0, 1),
        )
        d_slow = evasive_displacement(
            Fraction(2, 1), Fraction(2, 1), Fraction(1, 10), Fraction(10, 1)
        )
        d_fast = evasive_displacement(
            Fraction(2, 1), Fraction(5, 1), Fraction(1, 10), Fraction(10, 1)
        )
        self.assertGreater(d_slow, d_fast)
        self.assertGreater(d_fast, 0)

        self.assertEqual(dipole_power_ratio(Fraction(1, 2)), Fraction(1, 64))
        self.assertEqual(dipole_power_ratio(Fraction(2, 1)), Fraction(64, 1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            spherical_pressure(Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            startle_horizon(Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            evasive_displacement(Fraction(1), Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            dipole_power_ratio(Fraction(0))


if __name__ == "__main__":
    unittest.main()
