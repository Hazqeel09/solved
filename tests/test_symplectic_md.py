"""Tests for the harmonic-oscillator Euler / Velocity-Verlet facts and the OU variance fixed point.

Oracles: Velocity-Verlet in its defining force form versus the closed matrix form; repeated
exact iteration (Fractions) of orbits for bounded, parabolic and unstable step sizes; an explicit
rational eigenpair for omega * h > 2; exact enumeration of a two-point noise distribution.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction
from itertools import product

from solved.symplectic_md import (
    euler_step,
    langevin_fdt_noise_var,
    matrix_det,
    matrix_trace,
    mech_energy,
    verlet_matrix,
    verlet_shadow_hamiltonian,
    verlet_step,
    verlet_step_force_form,
)

F = Fraction


class EulerTests(unittest.TestCase):
    def test_energy_amplification_n_steps(self) -> None:
        omega, h = F(2), F(1, 2)
        x, v = F(3), F(1)
        e0 = mech_energy(omega, x, v)
        for n in range(1, 8):
            x, v = euler_step(omega, h, x, v)
            self.assertEqual(mech_energy(omega, x, v), (1 + (omega * h) ** 2) ** n * e0)

    def test_zero_energy_state_stays_zero(self) -> None:
        self.assertEqual(euler_step(F(1), F(1), F(0), F(0)), (0, 0))

    def test_random_amplification(self) -> None:
        rng = random.Random(1)
        for _ in range(100):
            omega, h = (
                F(rng.randint(1, 9), rng.randint(1, 5)),
                F(rng.randint(1, 9), rng.randint(1, 5)),
            )
            x, v = F(rng.randint(-9, 9)), F(rng.randint(-9, 9))
            xn, vn = euler_step(omega, h, x, v)
            self.assertEqual(
                mech_energy(omega, xn, vn), (1 + omega**2 * h**2) * mech_energy(omega, x, v)
            )


class VerletTests(unittest.TestCase):
    def test_force_form_equals_matrix_form(self) -> None:
        rng = random.Random(2)
        for _ in range(200):
            omega, h = (
                F(rng.randint(1, 9), rng.randint(1, 5)),
                F(rng.randint(1, 9), rng.randint(1, 5)),
            )
            x, v = (
                F(rng.randint(-9, 9), rng.randint(1, 4)),
                F(rng.randint(-9, 9), rng.randint(1, 4)),
            )
            self.assertEqual(verlet_step(omega, h, x, v), verlet_step_force_form(omega, h, x, v))

    def test_determinant_one_and_matrix_acts_as_step(self) -> None:
        rng = random.Random(3)
        for _ in range(100):
            omega, h = (
                F(rng.randint(1, 9), rng.randint(1, 5)),
                F(rng.randint(1, 9), rng.randint(1, 5)),
            )
            m = verlet_matrix(omega, h)
            self.assertEqual(matrix_det(m), 1)
            x, v = F(rng.randint(-5, 5)), F(rng.randint(-5, 5))
            self.assertEqual(
                (m[0][0] * x + m[0][1] * v, m[1][0] * x + m[1][1] * v), verlet_step(omega, h, x, v)
            )
            self.assertEqual(matrix_trace(m), 2 - omega**2 * h**2)

    def test_shadow_form_conserved_over_many_steps(self) -> None:
        for omega, h in [(F(2), F(1, 2)), (F(1), F(3, 2)), (F(3), F(1, 3)), (F(5, 2), F(1))]:
            x, v = F(3), F(-1)
            h0 = verlet_shadow_hamiltonian(omega, h, x, v)
            for _ in range(40):
                x, v = verlet_step(omega, h, x, v)
                self.assertEqual(verlet_shadow_hamiltonian(omega, h, x, v), h0)

    def test_true_energy_is_not_conserved(self) -> None:
        omega, h = F(2), F(1, 2)
        x, v = verlet_step(omega, h, F(3), F(1))
        self.assertNotEqual(mech_energy(omega, x, v), mech_energy(omega, F(3), F(1)))

    def test_trace_criterion_both_sides(self) -> None:
        for omega, h, stable in [
            (F(1), F(1), True),
            (F(1), F(19, 10), True),
            (F(1), F(21, 10), False),
            (F(5, 2), F(1), False),
            (F(1, 10), F(10), True),  # omega h = 1
        ]:
            tr = matrix_trace(verlet_matrix(omega, h))
            self.assertEqual(abs(tr) < 2, stable)
            self.assertEqual(omega * h < 2, stable)
            self.assertEqual(tr < -2, omega * h > 2)

    def test_bounded_orbit_below_two(self) -> None:
        omega, h = F(1), F(3, 2)  # omega h = 3/2 < 2
        x, v = F(1), F(0)
        peak = abs(x)
        for _ in range(150):
            x, v = verlet_step(omega, h, x, v)
            peak = max(peak, abs(x))
        # a bounded linear orbit of a det-1, |tr|<2 matrix stays below the ellipse extent
        self.assertLess(peak, 10)

    def test_rational_eigenpair_above_two_gives_geometric_growth(self) -> None:
        omega, h = F(5, 2), F(1)  # omega h = 5/2 > 2; c = -17/8, lambda = -4
        c = 1 - omega**2 * h**2 / 2
        self.assertEqual(c, F(-17, 8))
        lam = F(-4)
        vec = (h, lam - c)
        self.assertEqual(verlet_step(omega, h, *vec), (lam * vec[0], lam * vec[1]))
        x, v = vec
        for n in range(1, 8):
            x, v = verlet_step(omega, h, x, v)
            self.assertEqual((x, v), (lam**n * vec[0], lam**n * vec[1]))
        self.assertGreater(abs(lam), 1)

    def test_boundary_two_is_parabolic_not_stable(self) -> None:
        # omega h = 2: M = [[-1, 1], [0, -1]]; the x-component grows linearly for v0 != 0
        omega, h = F(2), F(1)
        self.assertEqual(verlet_matrix(omega, h), ((F(-1), F(1)), (F(0), F(-1))))
        x, v = F(0), F(1)
        for n in range(1, 30):
            x, v = verlet_step(omega, h, x, v)
            self.assertEqual(abs(x), n)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            euler_step(F(0), F(1), F(1), F(0))
        with self.assertRaises(ValueError):
            verlet_step(F(1), F(0), F(1), F(0))
        with self.assertRaises(ValueError):
            verlet_step_force_form(F(-1), F(1), F(1), F(0))
        with self.assertRaises(ValueError):
            verlet_matrix(F(1), F(-1))


class LangevinVarianceTests(unittest.TestCase):
    def test_variance_fixed_point_by_enumeration(self) -> None:
        # v uniform on {-1, +1} (variance 1), xi uniform on {-1, +1} independent, gamma = 3/5
        gamma, vt = F(3, 5), F(1)
        sigma2 = langevin_fdt_noise_var(gamma, vt)
        self.assertEqual(sigma2, F(16, 25))
        sigma = F(4, 5)
        second_moment = sum(
            F(1, 4) * (gamma * v + sigma * xi) ** 2 for v, xi in product((-1, 1), repeat=2)
        )
        mean = sum(F(1, 4) * (gamma * v + sigma * xi) for v, xi in product((-1, 1), repeat=2))
        self.assertEqual(mean, 0)
        self.assertEqual(second_moment, vt)

    def test_wrong_noise_changes_variance(self) -> None:
        gamma, vt = F(3, 5), F(1)
        for sigma in (F(1, 2), F(1)):
            second = sum(
                F(1, 4) * (gamma * v + sigma * xi) ** 2 for v, xi in product((-1, 1), repeat=2)
            )
            self.assertNotEqual(second, vt)

    def test_noise_variance_formula_and_validation(self) -> None:
        self.assertEqual(langevin_fdt_noise_var(F(4, 5), F(5)), F(9, 5))
        self.assertEqual(langevin_fdt_noise_var(F(0), F(2)), F(2))
        self.assertEqual(langevin_fdt_noise_var(F(-1, 2), F(4)), F(3))
        for g, t in [(F(1), F(1)), (F(-1), F(1)), (F(1, 2), F(0))]:
            with self.assertRaises(ValueError):
                langevin_fdt_noise_var(g, t)


if __name__ == "__main__":
    unittest.main()
