"""Tests for solved.debye_huckel with independent oracles.

Oracles: high-precision numerical differentiation (mpmath) of the screened profile against the
radial equation and Gauss's law; a finite-difference boundary-value solve of (r phi)'' =
kappa^2 (r phi) (a float sanity check); the Debye length rebuilt from physical constants.
"""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

import mpmath

from solved.debye_huckel import (
    cutoff_tail_ceiling,
    debye_length,
    debye_length_from_ions,
    manning_condensation,
    screened_profile,
    surface_constant,
    yukawa_potential,
)


def phi_mp(c, kappa, r):
    return c * mpmath.exp(-kappa * r) / r


class RadialEquationTests(unittest.TestCase):
    def test_profile_solves_radial_equation_numerically(self) -> None:
        with mpmath.workdps(40):
            for c, kappa, r in [(1, 0.7, 1.3), (-2.5, 2.0, 0.4), (3, 0.05, 7.0), (1, 0, 2.0)]:
                c, kappa, r = mpmath.mpf(c), mpmath.mpf(kappa), mpmath.mpf(r)

                def flux(s, c=c, kappa=kappa):
                    return s**2 * mpmath.diff(lambda x: phi_mp(c, kappa, x), s)

                lhs = mpmath.diff(flux, r) / r**2
                rhs = kappa**2 * phi_mp(c, kappa, r)
                self.assertLess(abs(lhs - rhs), mpmath.mpf(10) ** -15 * (1 + abs(rhs)))

    def test_gauss_law_fixes_constant(self) -> None:
        with mpmath.workdps(40):
            for q, kappa, a, eps in [
                (1.0, 0.5, 2.0, 80.0),
                (-3.0, 0.0, 1.0, 1.0),
                (2.0, 3.0, 0.3, 5.0),
            ]:
                c = surface_constant(q, kappa, a, eps)
                dphi = mpmath.diff(
                    lambda x: phi_mp(mpmath.mpf(c), mpmath.mpf(kappa), x), mpmath.mpf(a)
                )
                flux = -4 * mpmath.pi * eps * mpmath.mpf(a) ** 2 * dphi
                self.assertLess(abs(flux - q), 1e-9)

    def test_point_ion_limit_is_coulomb_at_zero_salt(self) -> None:
        q, eps, r = 1.7, 3.0, 2.2
        c = surface_constant(q, 0.0, 0.5, eps)
        self.assertAlmostEqual(c, q / (4 * math.pi * eps), places=15)
        self.assertAlmostEqual(screened_profile(c, 0.0, r), q / (4 * math.pi * eps * r), places=15)
        # small ion radius, nonzero kappa: C approaches q/(4 pi eps)
        self.assertAlmostEqual(
            surface_constant(q, 1.0, 1e-9, eps), q / (4 * math.pi * eps), places=8
        )

    def test_finite_difference_bvp_sanity(self) -> None:
        """Float sanity check: solve u'' = kappa^2 u, u(a)=a phi(a), u(L)=0 by finite differences."""
        kappa, a, length, n = 1.0, 1.0, 12.0, 1200
        c = 1.0
        h = (length - a) / n
        ua = a * screened_profile(c, kappa, a)
        # tridiagonal system for interior points
        lower = [1.0] * (n - 1)
        diag = [-(2.0 + kappa**2 * h**2)] * (n - 1)
        upper = [1.0] * (n - 1)
        rhs = [0.0] * (n - 1)
        rhs[0] = -ua
        for i in range(1, n - 1):  # Thomas algorithm
            w = lower[i] / diag[i - 1]
            diag[i] -= w * upper[i - 1]
            rhs[i] -= w * rhs[i - 1]
        sol = [0.0] * (n - 1)
        sol[-1] = rhs[-1] / diag[-1]
        for i in range(n - 3, -1, -1):
            sol[i] = (rhs[i] - upper[i] * sol[i + 1]) / diag[i]
        for k in (100, 300, 600):
            r = a + (k + 1) * h
            self.assertLess(abs(sol[k] / r - screened_profile(c, kappa, r)), 1e-4)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            screened_profile(1.0, -1.0, 1.0)
        with self.assertRaises(ValueError):
            screened_profile(1.0, 1.0, 0.0)
        with self.assertRaises(ValueError):
            surface_constant(1.0, 1.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            surface_constant(1.0, 1.0, 1.0, 0.0)


class DebyeLengthTests(unittest.TestCase):
    def test_scaling(self) -> None:
        ld1, ld4 = debye_length(3.04, 0.15), debye_length(3.04, 0.60)
        self.assertAlmostEqual(ld4, ld1 / 2.0, places=14)
        self.assertAlmostEqual(ld1 * ld1 * 0.15, 3.04 * 3.04, places=12)

    def test_from_physical_constants(self) -> None:
        # 1:1 electrolyte, 25 C water: 0.304 nm / sqrt(I[M]) (standard textbook value)
        for molar in (0.001, 0.01, 0.1, 1.0):
            ld = debye_length_from_ions([molar, molar], [1, -1], 78.4, 298.15)
            self.assertAlmostEqual(
                ld * 1e9, 0.304 / math.sqrt(molar), delta=0.002 / math.sqrt(molar)
            )
        # ionic strength I = (1/2) sum c z^2; a 2:1 salt has I = 3c: compare to 1:1 at same I
        c = 0.01
        ld21 = debye_length_from_ions([c, 2 * c], [2, -1], 78.4, 298.15)
        ld11 = debye_length_from_ions([3 * c, 3 * c], [1, -1], 78.4, 298.15)
        self.assertAlmostEqual(ld21, ld11, delta=1e-12)
        # quadrupling concentrations halves the length
        a = debye_length_from_ions([0.01, 0.01], [1, -1], 78.4, 298.15)
        b = debye_length_from_ions([0.04, 0.04], [1, -1], 78.4, 298.15)
        self.assertAlmostEqual(b, a / 2, delta=1e-15)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            debye_length(1.0, 0.0)
        with self.assertRaises(ValueError):
            debye_length_from_ions([], [], 78.0, 300.0)
        with self.assertRaises(ValueError):
            debye_length_from_ions([0.0], [1], 78.0, 300.0)
        with self.assertRaises(ValueError):
            debye_length_from_ions([0.1], [1, 2], 78.0, 300.0)
        with self.assertRaises(ValueError):
            debye_length_from_ions([0.1], [1], 0.0, 300.0)


class YukawaAndCutoffTests(unittest.TestCase):
    def test_monotone_screening(self) -> None:
        u_low, u_hi = yukawa_potential(-1.0, 0.1, 2.0), yukawa_potential(-1.0, 0.3, 2.0)
        self.assertLess(u_low, u_hi)
        self.assertLess(u_hi, 0.0)
        self.assertLess(abs(u_low), 0.5)
        rs = [0.5 * k for k in range(1, 40)]
        vals = [yukawa_potential(1.0, 0.4, r) for r in rs]
        self.assertTrue(all(a > b for a, b in zip(vals, vals[1:])))

    def test_cutoff_ceiling_pointwise(self) -> None:
        ceil = cutoff_tail_ceiling(2.5, 0.2, 10.0)
        for r in (10.0, 10.5, 12.0, 50.0):
            self.assertLessEqual(abs(yukawa_potential(-2.5, 0.2, r)), ceil)
        self.assertEqual(abs(yukawa_potential(-2.5, 0.2, 10.0)), ceil)
        self.assertGreater(abs(yukawa_potential(-2.5, 0.2, 9.0)), ceil)  # below cutoff: exceeds
        self.assertEqual(cutoff_tail_ceiling(0.0, 0.2, 10.0), 0.0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            yukawa_potential(1.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            cutoff_tail_ceiling(-1.0, 0.1, 5.0)


class ManningTests(unittest.TestCase):
    def test_threshold_arithmetic(self) -> None:
        xi, theta, eff = manning_condensation(Fraction(71, 10), Fraction(17, 10))
        self.assertEqual((xi, theta + eff, eff), (Fraction(71, 17), 1, Fraction(17, 71)))
        xi1, theta1, eff1 = manning_condensation(Fraction(1), Fraction(1))
        self.assertEqual((xi1, theta1, eff1), (1, 0, 1))  # boundary xi = 1: no condensation
        xi0, theta0, eff0 = manning_condensation(Fraction(7, 10), Fraction(1))
        self.assertEqual((theta0, eff0), (0, 1))
        for lb in (Fraction(k, 7) for k in range(1, 30)):
            xi, theta, eff = manning_condensation(lb, Fraction(1))
            self.assertEqual(xi > 1, theta > 0)
            self.assertTrue(0 <= theta < 1 and 0 < eff <= 1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            manning_condensation(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            manning_condensation(Fraction(1), Fraction(-1))


if __name__ == "__main__":
    unittest.main()
