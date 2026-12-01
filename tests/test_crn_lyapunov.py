"""Tests for Horn-Jackson CRN Lyapunov dissipation, detailed balance, and Birch uniqueness."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.crn_lyapunov import (
    birch_inner_product,
    complex_balanced_lyapunov_derivative,
    detailed_balance_dissipation,
    pseudo_helmholtz_free_energy,
    stoichiometric_conservation_drift,
    verify_complex_balance,
)


class CRNLyapunovTests(unittest.TestCase):
    def test_pseudo_helmholtz_and_detailed_balance(self) -> None:
        c_star = [1.5, 2.0, 0.5]
        self.assertAlmostEqual(pseudo_helmholtz_free_energy(c_star, c_star), 0.0, places=15)
        self.assertGreater(pseudo_helmholtz_free_energy([1.0, 3.0, 0.8], c_star), 0.0)
        self.assertAlmostEqual(detailed_balance_dissipation(2.5, 2.5), 0.0, places=15)
        self.assertGreater(detailed_balance_dissipation(3.0, 1.0), 0.0)
        self.assertGreater(detailed_balance_dissipation(1.0, 3.0), 0.0)

    def test_horn_jackson_complex_balanced_cycle_dissipation(self) -> None:
        # 3-complex unidirectional cycle (complex-balanced, NOT detailed-balanced!)
        flux_frac = [
            [Fraction(0), Fraction(3), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(3)],
            [Fraction(3), Fraction(0), Fraction(0)],
        ]
        self.assertTrue(verify_complex_balance(flux_frac))
        flux_float = [[float(x) for x in row] for row in flux_frac]
        # At equilibrium psi = [0, 0, 0]: dG/dt = 0
        self.assertAlmostEqual(
            complex_balanced_lyapunov_derivative(flux_float, [0.0, 0.0, 0.0]), 0.0, places=15
        )
        # Away from equilibrium: strictly negative dissipation!
        for psi in ([0.5, -0.2, 0.1], [-1.0, 2.0, 0.0], [0.0, 0.0, 1.5]):
            self.assertLess(complex_balanced_lyapunov_derivative(flux_float, psi), 0.0)

    def test_stoichiometric_conservation_and_birch_uniqueness(self) -> None:
        # Reversible dimerization 2A <-> B: S = [[-2], [1]], conservation ell = [1, 2]
        stoich = [[Fraction(-2), Fraction(2)], [Fraction(1), Fraction(-1)]]
        ell = [Fraction(1), Fraction(2)]
        for fluxes in ([Fraction(3), Fraction(1)], [Fraction(-5, 2), Fraction(7, 3)]):
            self.assertEqual(stoichiometric_conservation_drift(stoich, ell, fluxes), Fraction(0))

        self.assertAlmostEqual(birch_inner_product([2.0, 1.0], [2.0, 1.0]), 0.0, places=15)
        self.assertGreater(birch_inner_product([2.0, 1.0], [1.0, 1.5]), 0.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            pseudo_helmholtz_free_energy([0.0, 1.0], [1.0, 1.0])
        with self.assertRaises(ValueError):
            detailed_balance_dissipation(0.0, 1.0)
        with self.assertRaises(ValueError):
            birch_inner_product([1.0], [-1.0])
        self.assertFalse(
            verify_complex_balance([[Fraction(0), Fraction(2)], [Fraction(1), Fraction(0)]])
        )


if __name__ == "__main__":
    unittest.main()
