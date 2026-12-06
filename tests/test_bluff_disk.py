"""Tests for solved.bluff_disk.

Oracles are independent of the closed forms: mpmath quadrature of the source kernel, mpmath
Taylor ODE integration of the fall ODE, and exact Fraction force comparison.  Quadrature and ODE
comparisons are numerical sanity checks, not certificates (the certificates are the Lean proofs).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import mpmath as mp

from solved.bluff_disk import (
    drag_force_ratio_exceeds_stokes,
    finite_disk_axial_decay,
    newtonian_terminal_velocity,
    quadratic_drag_fall_velocity,
    source_disc_axis_profile,
    stokes_newton_crossover_re,
    tilted_duct_aperture,
)


class SourceDiscTests(unittest.TestCase):
    @mp.workdps(30)
    def test_profile_equals_ring_integral(self) -> None:
        """Non-certificate: quadrature of the point-source kernel over the disc."""
        for radius, z in [(1, 0.5), (1, 1), (0.03, 0.005), (0.03, 0.09), (2, 10), (1, 1e-3)]:
            integral = mp.quad(lambda r, z=z: r * z / (r * r + z * z) ** 1.5, [0, radius])
            self.assertAlmostEqual(float(integral), source_disc_axis_profile(radius, z), places=12)

    def test_boundary_values(self) -> None:
        self.assertEqual(source_disc_axis_profile(0.03, 0.0), 1.0)
        lo, ex, hi = finite_disk_axial_decay(0.03, 0.0)
        self.assertEqual((lo, ex, hi), (0.5, 1.0, math.inf))

    def test_monotone_and_envelope_strict(self) -> None:
        rng = random.Random(7)
        for _ in range(300):
            radius = rng.uniform(0.01, 5.0)
            z1 = rng.uniform(1e-3, 5.0)
            z2 = z1 + rng.uniform(1e-3, 5.0)
            lo, ex, hi = finite_disk_axial_decay(radius, z1)
            self.assertLess(lo, ex)
            self.assertLess(ex, hi)
            self.assertLess(source_disc_axis_profile(radius, z2), ex)
            self.assertGreater(ex, 0.0)

    def test_envelope_slack_near_disc_and_tight_far(self) -> None:
        # Near the disc the upper bound R^2/(2 z^2) is very loose; far away both bounds close.
        lo, ex, hi = finite_disk_axial_decay(1.0, 0.01)
        self.assertGreater(hi / ex, 1000)
        lo, ex, hi = finite_disk_axial_decay(1.0, 1000.0)
        self.assertAlmostEqual(ex / hi, 1.0, places=5)
        self.assertAlmostEqual(ex / lo, 1.0, places=5)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            finite_disk_axial_decay(0.0, 1.0)
        with self.assertRaises(ValueError):
            source_disc_axis_profile(1.0, -0.1)


class DragTests(unittest.TestCase):
    def test_terminal_velocity_balances_weight(self) -> None:
        m, g, rho, cd, area = 0.0025, 9.81, 1.225, 1.1, 1.2e-5
        vt = newtonian_terminal_velocity(m, g, rho, cd, area)
        self.assertAlmostEqual(0.5 * rho * cd * area * vt * vt, m * g, places=14)
        self.assertLess(newtonian_terminal_velocity(m, g, rho, 1.5, area), vt)

    @mp.workdps(30)
    def test_fall_solution_matches_ode_oracle(self) -> None:
        """Non-certificate: mpmath Taylor integration of v' = g - k v^2 from rest."""
        m, g, rho, cd, area = 0.5, 9.81, 1.2, 0.8, 0.01
        k = rho * cd * area / (2 * m)
        sol = mp.odefun(lambda t, v: g - k * v * v, 0, 0)
        vt = newtonian_terminal_velocity(m, g, rho, cd, area)
        prev = 0.0
        for t in (0.0, 0.1, 0.5, 1.0, 3.0, 8.0):
            exact = float(sol(t))
            self.assertAlmostEqual(quadratic_drag_fall_velocity(m, g, rho, cd, area, t), exact, 9)
            self.assertGreaterEqual(exact, prev)
            self.assertLess(exact, vt)
            prev = exact
        self.assertAlmostEqual(quadratic_drag_fall_velocity(m, g, rho, cd, area, 1e4), vt, 12)
        self.assertEqual(quadratic_drag_fall_velocity(m, g, rho, cd, area, 0.0), 0.0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            newtonian_terminal_velocity(0.0, 9.8, 1.2, 1.0, 1.0)
        with self.assertRaises(ValueError):
            quadratic_drag_fall_velocity(1.0, 9.8, 1.2, 1.0, 1.0, -1.0)


class CrossoverTests(unittest.TestCase):
    def test_exact_force_comparison(self) -> None:
        """Exact Fraction forces F_S = 3 pi mu d v, F_N = rho Cd (pi d^2/4) v^2 / 2.

        The sign of F_N - F_S does not depend on the value of pi > 0, so a rational stand-in is
        used; Re = rho v d / mu is computed from the same inputs.
        """
        pi = Fraction(22, 7)
        rng = random.Random(3)
        for _ in range(200):
            mu, rho, d, v, cd = (Fraction(rng.randint(1, 50), rng.randint(1, 20)) for _ in range(5))
            fs = 3 * pi * mu * d * v
            fn = Fraction(1, 2) * rho * cd * (pi * d * d / 4) * v * v
            re = rho * v * d / mu
            sign = (fn > fs) - (fn < fs)
            self.assertEqual(sign, drag_force_ratio_exceeds_stokes(re, cd))

    def test_equality_at_crossover(self) -> None:
        cd = Fraction(6, 5)
        self.assertEqual(stokes_newton_crossover_re(cd), Fraction(20, 1))
        self.assertEqual(drag_force_ratio_exceeds_stokes(Fraction(20), cd), 0)
        self.assertEqual(drag_force_ratio_exceeds_stokes(Fraction(21), cd), 1)
        self.assertEqual(drag_force_ratio_exceeds_stokes(Fraction(19), cd), -1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            stokes_newton_crossover_re(Fraction(0))
        with self.assertRaises(ValueError):
            drag_force_ratio_exceeds_stokes(Fraction(0), Fraction(1))


class ApertureTests(unittest.TestCase):
    def test_monotone_and_bounds(self) -> None:
        a1, a2 = tilted_duct_aperture(10.0, 0.3), tilted_duct_aperture(10.0, 0.8)
        self.assertGreater(a1, a2)
        self.assertLess(a1, 10.0)
        self.assertEqual(tilted_duct_aperture(3.0, 0.0), 3.0)
        self.assertAlmostEqual(tilted_duct_aperture(3.0, math.pi / 2), 0.0, places=15)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            tilted_duct_aperture(1.0, math.pi)
        with self.assertRaises(ValueError):
            tilted_duct_aperture(0.0, 0.1)


if __name__ == "__main__":
    unittest.main()
