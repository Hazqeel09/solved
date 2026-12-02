"""Tests for SSM ZOH/Tustin discretization stability, BIBO gain, and memory horizon bounds."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.ssm_stability import (
    discretize_scalar_decay,
    ssm_bibo_gain_bound,
    ssm_memory_horizon_ceiling,
)


class SSMStabilityTests(unittest.TestCase):
    def test_discretization_stability_and_euler_blowup(self) -> None:
        zoh, euler, tustin = discretize_scalar_decay(3.0, 1.0)
        self.assertTrue(0.0 < zoh < 1.0)
        self.assertGreaterEqual(abs(euler), 1.0)  # lam * dt = 3 >= 2 destabilizes Euler
        self.assertLess(abs(tustin), 1.0)  # Tustin unconditionally A-stable

    def test_bibo_gain_and_memory_horizon(self) -> None:
        fin, inf = ssm_bibo_gain_bound(Fraction(1, 2), Fraction(3), Fraction(2), 4)
        self.assertEqual(inf, Fraction(12))
        self.assertEqual(fin, Fraction(45, 4))
        self.assertLess(fin, inf)

        exact, linear = ssm_memory_horizon_ceiling(0.99, 0.1)
        self.assertLessEqual(exact, linear)
        self.assertGreater(exact, 220.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            discretize_scalar_decay(0.0, 1.0)
        with self.assertRaises(ValueError):
            ssm_bibo_gain_bound(Fraction(1), Fraction(1), Fraction(1), 5)
        with self.assertRaises(ValueError):
            ssm_memory_horizon_ceiling(1.0, 0.1)


if __name__ == "__main__":
    unittest.main()
