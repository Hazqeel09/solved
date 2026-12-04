"""Unit tests for solved.debye_huckel."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.debye_huckel import (
    cutoff_tail_ceiling,
    debye_length,
    manning_condensation,
    yukawa_potential,
)


class DebyeHuckelTests(unittest.TestCase):
    def test_yukawa_debye_cutoff_and_manning(self) -> None:
        u_low_salt = yukawa_potential(-1.0, 0.1, 2.0)
        u_hi_salt = yukawa_potential(-1.0, 0.3, 2.0)
        self.assertLess(u_low_salt, u_hi_salt)
        self.assertLess(u_hi_salt, 0.0)
        self.assertLess(abs(u_low_salt), 0.5)

        ld1 = debye_length(3.04, 0.15)
        ld4 = debye_length(3.04, 0.60)
        self.assertAlmostEqual(ld4, ld1 / 2.0, places=14)
        self.assertAlmostEqual(ld1 * ld1 * 0.15, 3.04 * 3.04, places=12)

        ceil = cutoff_tail_ceiling(2.5, 0.2, 10.0)
        self.assertLessEqual(abs(yukawa_potential(-2.5, 0.2, 12.0)), ceil)

        xi, theta, eff = manning_condensation(Fraction(71, 10), Fraction(17, 10))
        self.assertGreater(xi, 1)
        self.assertEqual(theta + eff, Fraction(1, 1))
        self.assertEqual(eff, Fraction(17, 71))

        xi0, theta0, eff0 = manning_condensation(Fraction(7, 10), Fraction(1, 1))
        self.assertLessEqual(xi0, 1)
        self.assertEqual(theta0, Fraction(0, 1))
        self.assertEqual(eff0, Fraction(1, 1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            yukawa_potential(1.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            debye_length(1.0, 0.0)
        with self.assertRaises(ValueError):
            cutoff_tail_ceiling(-1.0, 0.1, 5.0)
        with self.assertRaises(ValueError):
            manning_condensation(Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
