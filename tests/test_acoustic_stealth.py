"""Unit tests for solved.acoustic_stealth."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.acoustic_stealth import (
    critical_approach_speed,
    dipole_average_power,
    dipole_power_ratio,
    lateral_displacement,
    power_conserving_pressure,
    spherical_pressure,
    startle_horizon,
)

F = Fraction


class ElementaryTests(unittest.TestCase):
    def test_pressure_horizon_and_zero_evasion(self) -> None:
        p0, r0 = F(2), F(1, 2)
        self.assertEqual(spherical_pressure(p0, r0, F(4)), spherical_pressure(p0, r0, F(2)) / 2)
        rs = startle_horizon(p0, r0, F(1, 5))
        self.assertEqual(rs, 5)
        self.assertEqual(spherical_pressure(p0, r0, rs), F(1, 5))
        self.assertEqual(lateral_displacement(F(1, 5), F(4), F(1, 10), F(10)), 0)
        self.assertGreater(
            lateral_displacement(F(2), F(2), F(1, 10), F(10)),
            lateral_displacement(F(2), F(5), F(1, 10), F(10)),
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            spherical_pressure(F(0), F(1), F(1))
        with self.assertRaises(ValueError):
            startle_horizon(F(1), F(1), F(0))
        with self.assertRaises(ValueError):
            lateral_displacement(F(1), F(0), F(1), F(1))
        with self.assertRaises(ValueError):
            dipole_power_ratio(F(0))


class CriticalSpeedTests(unittest.TestCase):
    def test_exact_threshold_with_rational_sqrt(self) -> None:
        # ae = 2, s = 3  => rho = ae s^2 / 2 = 9; v* = Rs / (tr + 3)
        rs, tr, ae, rho = F(60), F(1, 2), F(2), F(9)
        vstar = rs / (tr + 3)
        self.assertEqual(lateral_displacement(rs, vstar, tr, ae), rho)
        self.assertGreater(lateral_displacement(rs, vstar * F(99, 100), tr, ae), rho)
        self.assertLess(lateral_displacement(rs, vstar * F(101, 100), tr, ae), rho)
        self.assertAlmostEqual(critical_approach_speed(rs, tr, ae, rho), float(vstar), places=12)

    def test_random_threshold_property(self) -> None:
        rng = random.Random(11)
        for _ in range(300):
            rs = F(rng.randint(1, 200), rng.randint(1, 5))
            tr = F(rng.randint(0, 20), 10)
            ae = F(rng.randint(1, 30), rng.randint(1, 3))
            rho = F(rng.randint(1, 40), rng.randint(1, 4))
            vs = critical_approach_speed(rs, tr, ae, rho)
            for scale in (0.9, 1.1):
                v = F(vs * scale).limit_denominator(10**9)
                above = lateral_displacement(rs, v, tr, ae) > rho
                self.assertEqual(above, v < F(vs).limit_denominator(10**12), (rs, tr, ae, rho))

    def test_validation_and_edge(self) -> None:
        with self.assertRaises(ValueError):
            critical_approach_speed(F(1), F(-1), F(1), F(1))
        with self.assertRaises(ValueError):
            critical_approach_speed(F(1), F(0), F(0), F(1))
        # zero reaction time: v* = Rs / s
        self.assertAlmostEqual(critical_approach_speed(F(6), F(0), F(2), F(9)), 2.0, places=14)


class DipoleTests(unittest.TestCase):
    def test_average_power_matches_closed_form_and_sixth_power(self) -> None:
        k, rho, c = 0.7, 1.2, 340.0
        for omega in (50.0, 100.0, 200.0):
            closed = k * k * omega**6 / (24.0 * math.pi * rho * c**3)
            self.assertAlmostEqual(dipole_average_power(k, omega, rho, c) / closed, 1.0, places=6)
        p1 = dipole_average_power(k, 100.0, rho, c)
        p2 = dipole_average_power(k, 200.0, rho, c)
        self.assertAlmostEqual(p2 / p1, 64.0, places=6)
        self.assertEqual(dipole_power_ratio(F(1, 2)), F(1, 64))

    def test_dipole_validation(self) -> None:
        with self.assertRaises(ValueError):
            dipole_average_power(1.0, 0.0, 1.0, 1.0)
        with self.assertRaises(ValueError):
            dipole_average_power(1.0, 1.0, 1.0, 1.0, steps=1)


class PowerConservationTests(unittest.TestCase):
    def test_constant_power_through_spheres(self) -> None:
        rho_c = 415.0
        p_ref, r_ref = 3.0, 0.5
        w_ref = 4 * math.pi * r_ref**2 * p_ref**2 / rho_c
        for r in (0.1, 1.0, 7.5, 100.0):
            p = power_conserving_pressure(p_ref, r_ref, r)
            self.assertAlmostEqual(4 * math.pi * r * r * p * p / rho_c, w_ref, places=6)
        with self.assertRaises(ValueError):
            power_conserving_pressure(1.0, 1.0, 0.0)


if __name__ == "__main__":
    unittest.main()
