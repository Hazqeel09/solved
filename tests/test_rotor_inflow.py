"""Tests for solved.rotor_inflow.

Oracles: bisection on the energy equation (independent of the closed-form root), mpmath Taylor ODE
integration of the Stokes equations, mpmath quadrature of the ring Biot-Savart integral, exact
Fraction streamline conservation.  Numerical comparisons are sanity checks, not certificates.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import mpmath as mp

from solved.rotor_inflow import (
    actuator_disc_residuals,
    actuator_disc_solution,
    bluff_body_streamline_radius,
    climb_induced_velocity,
    hover_induced_velocity,
    slipstream_lateral_deflection,
    stokes_ramp_slip,
    stokes_relaxation_state,
    upward_suction_capture_radius,
    vortex_cylinder_axis_velocity,
)


def bisect_induced_velocity(rho: float, area: float, thrust: float, vc: float) -> float:
    """Solve the conservation system by bisection on the energy residual (independent oracle).

    For a trial vi the momentum equation gives w = T / (rho A (Vc + vi)); the energy residual is
    then a function of vi alone, negative for small vi and positive for large vi.
    """

    def energy(vi: float) -> float:
        w = thrust / (rho * area * (vc + vi))
        return thrust * (vc + vi) - 0.5 * rho * area * (vc + vi) * ((vc + w) ** 2 - vc**2)

    lo, hi = 1e-12, 1e6
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if energy(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


class ActuatorDiscTests(unittest.TestCase):
    def test_closed_form_matches_bisection_oracle(self) -> None:
        rng = random.Random(11)
        for _ in range(40):
            rho, area, thrust = rng.uniform(0.1, 2.0), rng.uniform(0.01, 3.0), rng.uniform(0.1, 50)
            vc = rng.choice([0.0, rng.uniform(0.01, 20.0)])
            _, vi, w, aw = actuator_disc_solution(rho, area, thrust, vc)
            self.assertAlmostEqual(vi, bisect_induced_velocity(rho, area, thrust, vc), places=7)
            self.assertAlmostEqual(w, 2 * vi, places=12)
            res = actuator_disc_residuals(rho, area, thrust, vc, vi, w, aw)
            scale = thrust * (vc + vi) + 1.0
            for r in res:
                self.assertLess(abs(r), 1e-9 * scale)

    def test_hover_contraction_and_far_wake(self) -> None:
        vh, vi, w, aw = actuator_disc_solution(1.225, 0.2, 5.0, 0.0)
        self.assertAlmostEqual(vi, vh, places=12)
        self.assertAlmostEqual(w, 2 * vh, places=12)
        self.assertAlmostEqual(aw, 0.1, places=12)

    def test_climb_inequalities_and_limits(self) -> None:
        vh = hover_induced_velocity(0.22, 1.225, math.pi * 0.0155**2)
        for vc in (0.5, 1.5, 3.0, 100.0):
            vi = climb_induced_velocity(vc, vh)
            self.assertTrue(0.0 < vi < vh < vi + vc)
            self.assertAlmostEqual(vi * (vi + vc), vh * vh, places=12)
        # Large climb speed: vi ~ vh^2 / Vc.
        self.assertAlmostEqual(climb_induced_velocity(1e6, vh) * 1e6 / (vh * vh), 1.0, places=6)

    def test_validation(self) -> None:
        for args in [(0, 1, 1, 0), (1, 0, 1, 0), (1, 1, 0, 0), (1, 1, 1, -0.1)]:
            with self.assertRaises(ValueError):
                actuator_disc_solution(*args)
        with self.assertRaises(ValueError):
            climb_induced_velocity(-1.0, 1.0)
        with self.assertRaises(ValueError):
            hover_induced_velocity(0.0, 1.0, 1.0)


class CaptureRadiusTests(unittest.TestCase):
    def test_streamtube_conservation_and_monotonicity(self) -> None:
        radius, vh = 0.03, 1.7
        prev = math.inf
        for vc in (0.01, 0.1, 1.0, 5.0, 50.0, 5000.0):
            rc = upward_suction_capture_radius(radius, vc, vh)
            vi = climb_induced_velocity(vc, vh)
            self.assertAlmostEqual(rc * rc * vc / (radius * radius * (vc + vi)), 1.0, places=12)
            self.assertGreater(rc, radius)
            self.assertLess(rc, prev)
            prev = rc
        self.assertAlmostEqual(prev / radius, 1.0, places=3)  # tends to R for fast climb
        self.assertGreater(upward_suction_capture_radius(radius, 1e-6, vh), 100 * radius)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            upward_suction_capture_radius(1.0, 0.0, 1.0)


class StokesTests(unittest.TestCase):
    @mp.workdps(30)
    def test_constant_flow_matches_ode_oracle(self) -> None:
        """Non-certificate: mpmath integration of the system v' = (u - v)/tau, x' = v."""
        tau, u, v0 = 0.37, 2.5, -1.0
        sol = mp.odefun(lambda t, y: [(u - y[0]) / tau, y[0]], 0, [v0, 0])
        for t in (0.0, 0.2, 1.0, 4.0):
            v_exact, x_exact = (float(c) for c in sol(t))
            v, slip = stokes_relaxation_state(v0, u, tau, t)
            self.assertAlmostEqual(v, v_exact, places=10)
            self.assertAlmostEqual(slip, x_exact - u * t, places=9)
            self.assertLessEqual(abs(v - u), abs(v0 - u) + 1e-15)
            self.assertLessEqual(abs(slip), tau * abs(v0 - u) + 1e-15)

    @mp.workdps(30)
    def test_ramp_slip_matches_ode_oracle_and_steady_lag(self) -> None:
        tau, u0, a, v0 = 0.5, 1.0, 3.0, 4.0
        sol = mp.odefun(lambda t, v: (u0 + a * t - v) / tau, 0, v0)
        for t in (0.0, 0.3, 2.0, 6.0):
            self.assertAlmostEqual(
                stokes_ramp_slip(v0, u0, a, tau, t), float(sol(t)) - (u0 + a * t), places=9
            )
        # Starting at flow speed, slip magnitude increases to the steady lag a*tau, never above.
        slips = [abs(stokes_ramp_slip(u0, u0, a, tau, t)) for t in (0.0, 0.1, 1.0, 10.0, 100.0)]
        self.assertEqual(slips[0], 0.0)
        self.assertEqual(slips, sorted(slips))
        self.assertTrue(all(s <= a * tau for s in slips))
        self.assertAlmostEqual(slips[-1], a * tau, places=12)

    @mp.workdps(30)
    def test_radial_deflection_oracle_and_bounds(self) -> None:
        tau, ur = 0.25, 3.0
        sol = mp.odefun(lambda t, y: [(ur - y[0]) / tau, y[0]], 0, [0, 0])
        for big_t in (0.05, 0.5, 2.0, 10.0):
            exact = float(sol(big_t)[1])
            d = slipstream_lateral_deflection(ur, big_t, tau)
            self.assertAlmostEqual(d, exact, places=9)
            self.assertTrue(0.0 < d < ur * big_t)
        # Light particle (tau -> 0) follows the flow: deflection -> ur * T.
        self.assertAlmostEqual(slipstream_lateral_deflection(ur, 1.0, 1e-9) / ur, 1.0, places=8)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            stokes_relaxation_state(1.0, 0.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            stokes_relaxation_state(1.0, 0.0, 1.0, -1.0)
        with self.assertRaises(ValueError):
            slipstream_lateral_deflection(0.0, 1.0, 1.0)
        with self.assertRaises(ValueError):
            stokes_ramp_slip(0.0, 0.0, 1.0, -1.0, 1.0)


class VortexCylinderTests(unittest.TestCase):
    @mp.workdps(30)
    def test_axis_velocity_equals_ring_integral(self) -> None:
        """Non-certificate: quadrature of the ring Biot-Savart integral over the semi-infinite wake."""
        radius, gamma = 0.8, 3.0
        for z in (-2.0, -0.5, 0.0, 0.7, 5.0):
            integral = mp.quad(
                lambda s, z=z: radius**2 / (radius**2 + (s - z) ** 2) ** 1.5, [0, 1, mp.inf]
            )
            self.assertAlmostEqual(
                vortex_cylinder_axis_velocity(gamma, radius, z),
                float(0.5 * gamma * integral),
                places=10,
            )

    def test_half_rule_matches_momentum_theory(self) -> None:
        vh, vc, radius = 1.3, 0.0, 0.5
        vi = climb_induced_velocity(vc, vh)
        gamma = 2.0 * vi  # far-wake increment from momentum theory
        self.assertAlmostEqual(vortex_cylinder_axis_velocity(gamma, radius, 0.0), vi, places=14)
        self.assertAlmostEqual(vortex_cylinder_axis_velocity(gamma, radius, 1e8), gamma, places=7)
        # upstream decay equals vi * (1 - h / sqrt(R^2 + h^2))
        for h in (0.1, 1.0, 7.0):
            up = vortex_cylinder_axis_velocity(gamma, radius, -h)
            self.assertAlmostEqual(up, vi * (1 - h / math.hypot(radius, h)), places=13)
            self.assertLess(up, vi)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            vortex_cylinder_axis_velocity(1.0, 0.0, 1.0)


class BluffBodyTests(unittest.TestCase):
    def test_stream_function_conservation_exact(self) -> None:
        a, r = Fraction(1, 2), Fraction(7, 5)
        rho0_sq = Fraction(3, 10)
        rho_sq = bluff_body_streamline_radius(a, r, rho0_sq)
        self.assertEqual(rho_sq * (1 - (a / r) ** 3), rho0_sq)
        self.assertGreater(rho_sq, rho0_sq)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            bluff_body_streamline_radius(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            bluff_body_streamline_radius(Fraction(1), Fraction(2), Fraction(0))


if __name__ == "__main__":
    unittest.main()
