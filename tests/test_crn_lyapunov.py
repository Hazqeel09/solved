"""Tests for mass-action CRN Lyapunov dissipation, conservation and steady-state uniqueness."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

import sympy

from solved.crn_lyapunov import (
    complex_balanced_lyapunov_derivative,
    detailed_balance_dissipation,
    is_complex_balanced_state,
    log_pairing,
    mass_action_field,
    monomial,
    pseudo_helmholtz_free_energy,
    rk4_trajectory,
    stoichiometric_conservation_drift,
    verify_complex_balance,
)

F = Fraction

# 2A <-> B (kf = 1, kr = 2): complexes 2A and B over species (A, B)
DIMER_Y = [[2, 0], [0, 1]]
DIMER_K = [[F(0), F(1)], [F(2), F(0)]]
DIMER_STAR = [F(2), F(2)]  # kf a^2 = 4 = kr b

# A -> B -> C -> A with rates 1, 2, 4: complex-balanced but not detailed-balanced
CYCLE_Y = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
CYCLE_K = [[F(0), F(1), F(0)], [F(0), F(0), F(2)], [F(4), F(0), F(0)]]
CYCLE_STAR = [F(4), F(2), F(1)]  # a*1 = b*2 = c*4

# A + B <-> C (kf = 1, kr = 1)
BIMOL_Y = [[1, 1, 0], [0, 0, 1]]
BIMOL_K = [[F(0), F(1)], [F(1), F(0)]]
BIMOL_STAR = [F(2), F(1), F(2)]  # a*b = c


def helmholtz(c: list[float], c_star: list[Fraction]) -> float:
    return pseudo_helmholtz_free_energy(c, [float(x) for x in c_star])


class CRNLyapunovTests(unittest.TestCase):
    def test_pseudo_helmholtz_and_detailed_balance(self) -> None:
        c_star = [1.5, 2.0, 0.5]
        self.assertAlmostEqual(pseudo_helmholtz_free_energy(c_star, c_star), 0.0, places=15)
        self.assertGreater(pseudo_helmholtz_free_energy([1.0, 3.0, 0.8], c_star), 0.0)
        self.assertAlmostEqual(detailed_balance_dissipation(2.5, 2.5), 0.0, places=15)
        self.assertGreater(detailed_balance_dissipation(3.0, 1.0), 0.0)
        self.assertGreater(detailed_balance_dissipation(1.0, 3.0), 0.0)

    def test_flux_inequality_on_complex_balanced_cycle(self) -> None:
        # 3-complex unidirectional cycle (complex-balanced, NOT detailed-balanced)
        flux_frac = [
            [F(0), F(3), F(0)],
            [F(0), F(0), F(3)],
            [F(3), F(0), F(0)],
        ]
        self.assertTrue(verify_complex_balance(flux_frac))
        flux_float = [[float(x) for x in row] for row in flux_frac]
        self.assertAlmostEqual(
            complex_balanced_lyapunov_derivative(flux_float, [0.0, 0.0, 0.0]), 0.0, places=15
        )
        for psi in ([0.5, -0.2, 0.1], [-1.0, 2.0, 0.0], [0.0, 0.0, 1.5]):
            self.assertLess(complex_balanced_lyapunov_derivative(flux_float, psi), 0.0)

    def test_flux_inequality_fails_without_complex_balance(self) -> None:
        # Not complex-balanced: the inequality is false for some psi (the hypothesis is needed).
        flux = [[0.0, 1.0], [0.0, 0.0]]
        self.assertFalse(verify_complex_balance([[F(0), F(1)], [F(0), F(0)]]))
        self.assertGreater(complex_balanced_lyapunov_derivative(flux, [0.0, 1.0]), 0.0)

    def test_mass_action_steady_states_and_balance_are_exact(self) -> None:
        for y, k, star in (
            (DIMER_Y, DIMER_K, DIMER_STAR),
            (CYCLE_Y, CYCLE_K, CYCLE_STAR),
            (BIMOL_Y, BIMOL_K, BIMOL_STAR),
        ):
            self.assertEqual(mass_action_field(y, k, star), [F(0)] * len(star))
            self.assertTrue(is_complex_balanced_state(y, k, star))
        off = [F(1), F(1)]
        self.assertNotEqual(mass_action_field(DIMER_Y, DIMER_K, off), [F(0), F(0)])
        self.assertFalse(is_complex_balanced_state(DIMER_Y, DIMER_K, off))
        # irreversible 2-complex chain has no complex-balanced positive state
        self.assertFalse(
            is_complex_balanced_state([[1], [2]], [[F(0), F(1)], [F(0), F(0)]], [F(3)])
        )
        # monomial is the product of powers
        self.assertEqual(monomial([2, 1], [F(3), F(5)]), F(45))
        self.assertEqual(monomial([0, 0], [F(3), F(5)]), F(1))

    def test_field_identity_matches_flux_form(self) -> None:
        """sum_i ln(c_i/c*_i) c'_i equals sum_ab J_ab e^psi_a (psi_b - psi_a) (float sanity)."""
        rng_points = [[0.7, 1.9], [3.2, 0.4], [2.0, 2.0], [0.1, 5.0]]
        for c in rng_points:
            cs = [float(x) for x in DIMER_STAR]
            field = [float(v) for v in mass_action_field(DIMER_Y, DIMER_K, c)]
            lhs = sum(math.log(ci / si) * fi for ci, si, fi in zip(c, cs, field, strict=True))
            psi = [
                sum(y * math.log(ci / si) for y, ci, si in zip(row, c, cs, strict=True))
                for row in DIMER_Y
            ]
            flux = [
                [float(DIMER_K[a][b] * monomial(DIMER_Y[a], DIMER_STAR)) for b in range(2)]
                for a in range(2)
            ]
            rhs = complex_balanced_lyapunov_derivative(flux, psi)
            self.assertAlmostEqual(lhs, rhs, places=11)
            self.assertLessEqual(lhs, 1e-12)

    def test_lyapunov_function_decreases_along_numerical_trajectories(self) -> None:
        """RK4 (non-certificate): G non-increasing and decays; start points lie in the class of c*."""
        cases = (
            (DIMER_Y, DIMER_K, DIMER_STAR, [4.0, 1.0]),
            (DIMER_Y, DIMER_K, DIMER_STAR, [0.2, 2.9]),
            (CYCLE_Y, CYCLE_K, CYCLE_STAR, [0.5, 5.0, 1.5]),
            (BIMOL_Y, BIMOL_K, BIMOL_STAR, [3.0, 2.0, 1.0]),
        )
        for y, k, star, c0 in cases:
            kf = [[float(v) for v in row] for row in k]
            traj = rk4_trajectory(y, kf, c0, 0.005, 20000)
            values = [helmholtz(c, star) for c in traj]
            for before, after in zip(values, values[1:], strict=False):
                self.assertLessEqual(after, before + 1e-12)
            self.assertLess(values[-1], 0.2 * values[0])

    def test_conservation_laws(self) -> None:
        # 2A <-> B: ell = (1, 2); cycle: ell = (1, 1, 1); A + B <-> C: ell = (1, 0, 1), (0, 1, 1)
        for y, k, ell, point in (
            (DIMER_Y, DIMER_K, [F(1), F(2)], [F(3, 2), F(7, 5)]),
            (CYCLE_Y, CYCLE_K, [F(1)] * 3, [F(1, 3), F(5), F(2, 7)]),
            (BIMOL_Y, BIMOL_K, [F(1), F(0), F(1)], [F(1, 2), F(3), F(4)]),
            (BIMOL_Y, BIMOL_K, [F(0), F(1), F(1)], [F(1, 2), F(3), F(4)]),
        ):
            field = mass_action_field(y, k, point)
            self.assertEqual(sum(li * fi for li, fi in zip(ell, field, strict=True)), 0)
        # a vector that is not a conservation law is not conserved
        field = mass_action_field(DIMER_Y, DIMER_K, [F(3, 2), F(7, 5)])
        self.assertNotEqual(field[0] + field[1], 0)

        stoich = [[F(-2), F(2)], [F(1), F(-1)]]
        ell = [F(1), F(2)]
        for fluxes in ([F(3), F(1)], [F(-5, 2), F(7, 3)]):
            self.assertEqual(stoichiometric_conservation_drift(stoich, ell, fluxes), F(0))

    def test_uniqueness_per_stoichiometric_class_by_exact_solving(self) -> None:
        """Independent oracle: solve the steady-state equations exactly with sympy."""
        a, b = sympy.symbols("a b", positive=True)
        # 2A <-> B, class a + 2b = 6: unique positive steady state, equal to DIMER_STAR
        sols = sympy.solve([sympy.Eq(a**2, 2 * b), sympy.Eq(a + 2 * b, 6)], [a, b], dict=True)
        self.assertEqual(sols, [{a: 2, b: 2}])
        self.assertEqual([F(int(sols[0][a])), F(int(sols[0][b]))], DIMER_STAR)
        # other classes: still exactly one positive solution
        for total in (1, 2, 5, 11):
            roots = sympy.solve(
                [sympy.Eq(a**2, 2 * b), sympy.Eq(a + 2 * b, total)], [a, b], dict=True
            )
            self.assertEqual(len(roots), 1)
            self.assertTrue(roots[0][a] > 0 and roots[0][b] > 0)
        # cycle A -> B -> C -> A, class a + b + c = 7
        x, y_, z = sympy.symbols("x y z", positive=True)
        sols = sympy.solve(
            [
                sympy.Eq(-x + 4 * z, 0),
                sympy.Eq(x - 2 * y_, 0),
                sympy.Eq(2 * y_ - 4 * z, 0),
                sympy.Eq(x + y_ + z, 7),
            ],
            [x, y_, z],
            dict=True,
        )
        self.assertEqual(sols, [{x: 4, y_: 2, z: 1}])
        self.assertEqual([F(4), F(2), F(1)], CYCLE_STAR)

    def test_uniqueness_by_grid_scan_has_a_single_root(self) -> None:
        """A + B <-> C, class a + c = 3, b + c = 2: scan the steady-state residual for sign changes."""

        def residual(c: float) -> float:
            return (3.0 - c) * (2.0 - c) - c  # a*b - c with a = 3 - c, b = 2 - c

        grid = [i / 10000.0 * 2.0 for i in range(1, 10000)]  # 0 < c < 2
        sign_changes = sum(
            1
            for left, right in zip(grid, grid[1:], strict=False)
            if residual(left) * residual(right) < 0
        )
        self.assertEqual(sign_changes, 1)
        # the exact root of c^2 - 6c + 6 = 0 in (0, 2) is 3 - sqrt(3); check it is a steady state
        c_root = 3.0 - math.sqrt(3.0)
        field = mass_action_field(
            BIMOL_Y, [[0.0, 1.0], [1.0, 0.0]], [3 - c_root, 2 - c_root, c_root]
        )
        for value in field:
            self.assertAlmostEqual(float(value), 0.0, places=12)

    def test_log_pairing_properties(self) -> None:
        self.assertAlmostEqual(log_pairing([2.0, 1.0], [2.0, 1.0]), 0.0, places=15)
        self.assertGreater(log_pairing([2.0, 1.0], [1.0, 1.5]), 0.0)
        self.assertAlmostEqual(log_pairing([3.0], [1.0]), 2.0 * math.log(3.0), places=14)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            pseudo_helmholtz_free_energy([0.0, 1.0], [1.0, 1.0])
        with self.assertRaises(ValueError):
            detailed_balance_dissipation(0.0, 1.0)
        with self.assertRaises(ValueError):
            log_pairing([1.0], [-1.0])
        self.assertFalse(verify_complex_balance([[F(0), F(2)], [F(1), F(0)]]))
        with self.assertRaises(ValueError):
            mass_action_field(DIMER_Y, DIMER_K, [F(1), F(0)])
        with self.assertRaises(ValueError):
            mass_action_field(DIMER_Y, DIMER_K, [F(1)])
        with self.assertRaises(ValueError):
            mass_action_field(DIMER_Y, [[F(0), F(-1)], [F(0), F(0)]], [F(1), F(1)])
        with self.assertRaises(ValueError):
            mass_action_field([[1, -1], [0, 1]], DIMER_K, [F(1), F(1)])
        with self.assertRaises(ValueError):
            rk4_trajectory(DIMER_Y, [[0.0, 1.0], [2.0, 0.0]], [1.0, 1.0], 0.0, 3)
        with self.assertRaises(ValueError):
            stoichiometric_conservation_drift([[F(1)]], [F(1), F(1)], [F(1)])


if __name__ == "__main__":
    unittest.main()
