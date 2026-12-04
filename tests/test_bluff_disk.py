"""Unit tests for solved.bluff_disk."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.bluff_disk import (
    finite_disk_axial_decay,
    newtonian_terminal_velocity,
    stokes_newton_crossover_re,
    tilted_duct_aperture,
)


class BluffDiskTests(unittest.TestCase):
    def test_drag_disk_envelope_reynolds_and_aperture(self) -> None:
        m, g, rho, cd, area = 0.0025, 9.81, 1.225, 1.1, 1.2e-5
        vt = newtonian_terminal_velocity(m, g, rho, cd, area)
        self.assertAlmostEqual(0.5 * rho * cd * area * vt * vt, m * g, places=14)
        self.assertLess(newtonian_terminal_velocity(m, g, rho, 1.5, area), vt)

        lo0, ex0, _ = finite_disk_axial_decay(0.03, 0.0)
        self.assertEqual(ex0, 1.0)
        self.assertEqual(lo0, 0.5)
        prev = ex0
        for z in (0.005, 0.015, 0.03, 0.09):
            lo, ex, hi = finite_disk_axial_decay(0.03, z)
            self.assertLess(lo, ex)
            self.assertLess(ex, hi)
            self.assertLess(ex, prev)
            prev = ex

        self.assertEqual(stokes_newton_crossover_re(Fraction(6, 5)), Fraction(20, 1))
        a1 = tilted_duct_aperture(10.0, 0.3)
        a2 = tilted_duct_aperture(10.0, 0.8)
        self.assertGreater(a1, a2)
        self.assertLess(a1, 10.0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            newtonian_terminal_velocity(0.0, 9.8, 1.2, 1.0, 1.0)
        with self.assertRaises(ValueError):
            finite_disk_axial_decay(0.0, 1.0)
        with self.assertRaises(ValueError):
            stokes_newton_crossover_re(Fraction(0))
        with self.assertRaises(ValueError):
            tilted_duct_aperture(1.0, math.pi)


if __name__ == "__main__":
    unittest.main()
