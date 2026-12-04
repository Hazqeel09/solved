"""Unit tests for solved.info_thermo."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.info_thermo import (
    carnot_and_curzon_ahlborn,
    landauer_heat_floor,
    maxwell_demon_net_bound,
)


class InfoThermoTests(unittest.TestCase):
    def test_landauer_carnot_curzon_and_demon(self) -> None:
        q1 = landauer_heat_floor(1.380649e-23, 300.0, 1)
        q2 = landauer_heat_floor(1.380649e-23, 300.0, 2)
        self.assertAlmostEqual(q2, 2.0 * q1, places=32)

        tc, th, k_c = 300.0, 1200.0, 4.0
        eta_c, eta_ca, p_max = carnot_and_curzon_ahlborn(tc, th, k_c)
        self.assertAlmostEqual(eta_c, 0.75, places=14)
        self.assertAlmostEqual(eta_ca, 0.5, places=14)
        self.assertLess(eta_ca, eta_c)
        for x in (0.3, 0.4, 0.5, 0.7, 0.9):
            p_x = 0.5 * k_c * ((th + tc) - (th * x + tc / x))
            self.assertLessEqual(p_x, p_max + 1e-12)

        w_su, w_net = maxwell_demon_net_bound(Fraction(5), Fraction(2), Fraction(3))
        self.assertEqual(w_su, Fraction(1))
        self.assertEqual(w_net, Fraction(-5))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            landauer_heat_floor(1.0, 300.0, 0)
        with self.assertRaises(ValueError):
            carnot_and_curzon_ahlborn(400.0, 300.0)
        with self.assertRaises(ValueError):
            maxwell_demon_net_bound(Fraction(1), Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
