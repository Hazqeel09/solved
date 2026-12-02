"""Tests for Minnaert bubble resonance, off-resonance safety, and Leslie stage leverage."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.bubble_stage import (
    cavity_magnification,
    euler_lotka_value,
    leslie_r0,
    minnaert_constant,
    minnaert_sweep_band,
    survival_elasticity_ratio,
)


class BubbleStageTests(unittest.TestCase):
    def test_minnaert_sweep_and_off_resonance_safety(self) -> None:
        # Air bubble in water: gamma=1.4, P0=101325 Pa, rho=998 kg/m^3 -> C_M ~ 3.28 Hz*m
        cm = minnaert_constant(1.4, 101325.0, 998.0)
        self.assertAlmostEqual(cm, 3.28, delta=0.02)
        f_lo, f_hi = minnaert_sweep_band(1.4, 101325.0, 998.0, 1.0e-4, 1.5e-4)
        self.assertLess(f_lo, f_hi)
        self.assertAlmostEqual(f_lo * 1.5e-4, cm, places=12)
        self.assertAlmostEqual(f_hi * 1.0e-4, cm, places=12)

        # Resonance amplification 1/(2*zeta) vs quadratic off-resonance attenuation 1/(k^2 - 1)
        zeta = 0.05
        self.assertAlmostEqual(cavity_magnification(1.0, zeta), 1.0 / (2.0 * zeta), places=12)
        for k in (2.0, 5.0, 10.0):
            self.assertLessEqual(cavity_magnification(k, zeta), 1.0 / (k * k - 1.0))

    def test_leslie_r0_and_juvenile_vs_adult_phase_transition(self) -> None:
        surv = [Fraction(4, 5), Fraction(3, 4), Fraction(2, 3)]
        r0 = leslie_r0(surv, Fraction(2, 5), Fraction(5))
        self.assertEqual(r0, Fraction(10, 3))
        # Halving any juvenile stage halves R0 identically
        r0_half = leslie_r0(
            [Fraction(2, 5), Fraction(3, 4), Fraction(2, 3)], Fraction(2, 5), Fraction(5)
        )
        self.assertEqual(r0_half, r0 / 2)

        # Sharp phase transition at s_A = 1/2
        ej_lo, ea_lo, ratio_lo = survival_elasticity_ratio(Fraction(2, 5))
        self.assertGreater(ej_lo, ea_lo)
        self.assertEqual(ratio_lo, Fraction(3, 2))
        ej_hi, ea_hi, _ = survival_elasticity_ratio(Fraction(3, 5))
        self.assertLess(ej_hi, ea_hi)

    def test_euler_lotka_strict_monotonicity(self) -> None:
        c = [Fraction(0), Fraction(3, 5), Fraction(4, 5)]
        self.assertGreater(euler_lotka_value(c, Fraction(9, 10)), euler_lotka_value(c, Fraction(1)))
        self.assertGreater(euler_lotka_value(c, Fraction(1)), euler_lotka_value(c, Fraction(6, 5)))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            minnaert_sweep_band(1.4, 101325.0, 998.0, 2e-4, 1e-4)
        with self.assertRaises(ValueError):
            leslie_r0([Fraction(1, 2)], Fraction(1), Fraction(5))
        with self.assertRaises(ValueError):
            survival_elasticity_ratio(Fraction(0))


if __name__ == "__main__":
    unittest.main()
