"""Tests for rotor inflow momentum, Stokes relaxation, suction funneling, and bluff-body deflection."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.rotor_inflow import (
    bluff_body_streamline_radius,
    climb_induced_velocity,
    hover_induced_velocity,
    slipstream_lateral_deflection,
    stokes_relaxation_state,
    upward_suction_capture_radius,
)


class RotorInflowTests(unittest.TestCase):
    def test_rankine_froude_momentum_and_climb_quadratic(self) -> None:
        vh = hover_induced_velocity(thrust=0.22, density=1.225, area=math.pi * (0.0155**2))
        self.assertGreater(vh, 0.0)
        for vc in (0.5, 1.5, 3.0):
            vi = climb_induced_velocity(vc, vh)
            self.assertGreater(vi, 0.0)
            self.assertLess(vi, vh)
            self.assertGreater(vi + vc, vh)
            self.assertAlmostEqual(vi * (vi + vc), vh * vh, places=12)

    def test_upward_suction_magnification_and_monotonicity(self) -> None:
        r_disc = 0.0155
        vh = 2.0
        r_slow = upward_suction_capture_radius(r_disc, 0.5, vh)
        r_mid = upward_suction_capture_radius(r_disc, 1.5, vh)
        r_fast = upward_suction_capture_radius(r_disc, 4.0, vh)
        self.assertGreater(r_slow, r_mid)
        self.assertGreater(r_mid, r_fast)
        self.assertGreater(r_fast, r_disc)
        # Check exact closed-form dimensionless ratio
        expected_sq_ratio = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * (vh / 1.5) ** 2))
        self.assertAlmostEqual((r_mid / r_disc) ** 2, expected_sq_ratio, places=12)

    def test_stokes_relaxation_and_slipstream_deflection(self) -> None:
        v_t, dx_t = stokes_relaxation_state(v0=0.0, u_ambient=2.0, tau_s=0.005, t=0.02)
        self.assertLess(abs(v_t - 2.0), 2.0)
        self.assertLessEqual(abs(dx_t), 0.005 * 2.0)

        defl = slipstream_lateral_deflection(u_r=1.5, duration=0.05, tau_s=0.005)
        self.assertGreater(defl, 0.0)
        self.assertLess(defl, 1.5 * 0.05)

    def test_bluff_body_exact_rational_deflection(self) -> None:
        a = Fraction(1, 100)
        r = Fraction(2, 100)
        rho0_sq = Fraction(1, 10000)
        rho_sq = bluff_body_streamline_radius(a, r, rho0_sq)
        self.assertEqual(rho_sq, rho0_sq * Fraction(8, 7))
        self.assertGreater(rho_sq, rho0_sq)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            hover_induced_velocity(0.0, 1.2, 0.01)
        with self.assertRaises(ValueError):
            upward_suction_capture_radius(0.01, 0.0, 2.0)
        with self.assertRaises(ValueError):
            bluff_body_streamline_radius(Fraction(2), Fraction(2), Fraction(1))


if __name__ == "__main__":
    unittest.main()
