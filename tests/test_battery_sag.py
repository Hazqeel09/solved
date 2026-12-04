"""Unit tests for solved.battery_sag."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.battery_sag import (
    load_power_and_efficiency,
    max_power_point,
    mission_energy,
    peukert_effective_capacity,
    sag_thrust_fraction,
)


class BatterySagTests(unittest.TestCase):
    def test_max_power_sag_peukert_and_mission(self) -> None:
        voc, r_int = Fraction(42, 10), Fraction(1, 10)
        i_star, p_max, eta_star = max_power_point(voc, r_int)
        self.assertEqual(eta_star, Fraction(1, 2))
        p_off, eta_off = load_power_and_efficiency(voc, r_int, Fraction(10, 1))
        self.assertLess(p_off, p_max)
        self.assertGreater(eta_off, eta_star)
        self.assertEqual(p_max - p_off, r_int * (Fraction(10, 1) - i_star) ** 2)

        rem, loss = sag_thrust_fraction(Fraction(1, 4))
        self.assertEqual(rem, Fraction(9, 16))
        self.assertEqual(loss, Fraction(7, 16))
        self.assertGreater(loss, Fraction(1, 4))

        c_ref = peukert_effective_capacity(300.0, 1.0, 1.0, 1.15)
        c_hi = peukert_effective_capacity(300.0, 1.0, 10.0, 1.15)
        self.assertAlmostEqual(c_ref, 300.0, places=12)
        self.assertLess(c_hi, c_ref)

        e1 = mission_energy(Fraction(5), Fraction(15), Fraction(60), Fraction(10))
        e2 = mission_energy(Fraction(5), Fraction(15), Fraction(60), Fraction(20))
        self.assertLess(e1, e2)
        self.assertEqual(e1, Fraction(400))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            max_power_point(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            load_power_and_efficiency(Fraction(4), Fraction(1), Fraction(4))
        with self.assertRaises(ValueError):
            sag_thrust_fraction(Fraction(1))
        with self.assertRaises(ValueError):
            peukert_effective_capacity(300.0, 1.0, 5.0, 1.0)
        with self.assertRaises(ValueError):
            mission_energy(Fraction(10), Fraction(5), Fraction(10), Fraction(2))


if __name__ == "__main__":
    unittest.main()
