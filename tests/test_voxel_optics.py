"""Tests for solved.voxel_optics: closed forms vs. integration, interval enclosures, grid oracles."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction as F

import mpmath
import sympy as sp

from solved.mpmath_scope import iv_workdps
from solved.voxel_optics import (
    beam_fluence_iv,
    beam_separation_distance,
    beam_w2,
    contrast_constant,
    gaussian_axial_irradiance,
    jitter_mean_retention_2d,
    max_pointing_offset_for_retention,
    multibeam_contrast_ratio,
    pointing_jitter_fluence,
    rayleigh_range,
    total_fluence_iv,
)

UNIT_DIRS = [
    (F(1), F(0), F(0)),
    (F(0), F(1), F(0)),
    (F(1, 3), F(2, 3), F(2, 3)),
    (F(2, 7), F(3, 7), F(-6, 7)),
    (F(-3, 13), F(4, 13), F(12, 13)),
]


def certainly_le(a, b) -> bool:
    return a.b <= b.a


def certainly_lt(a, b) -> bool:
    return a.b < b.a


def same_value(a, b) -> bool:
    """Two enclosures of the same real number must intersect (and be narrow)."""
    return a.a <= b.b and b.a <= a.b and (a.b - a.a) < 1e-30 and (b.b - b.a) < 1e-30


def not_above(a, b) -> bool:
    """The enclosures do not refute a <= b."""
    return a.a <= b.b


class ExactIntegralTests(unittest.TestCase):
    def test_power_conservation_symbolic(self) -> None:
        P, w = sp.symbols("P w", positive=True)
        x, y = sp.symbols("x y", real=True)
        inner = sp.integrate(
            2 * P / (sp.pi * w**2) * sp.exp(-2 * (x**2 + y**2) / w**2), (x, -sp.oo, sp.oo)
        )
        total = sp.integrate(inner, (y, -sp.oo, sp.oo))
        self.assertEqual(sp.simplify(total - P), 0)

    @mpmath.workdps(30)
    def test_jitter_mean_symbolic_and_numeric(self) -> None:
        x = sp.symbols("x", real=True)
        for s, w in ((F(1), F(2)), (F(1, 2), F(3)), (F(3), F(1))):
            ss, ww = (
                sp.Rational(s.numerator, s.denominator),
                sp.Rational(w.numerator, w.denominator),
            )
            dens = sp.exp(-(x**2) / (2 * ss**2)) / sp.sqrt(2 * sp.pi * ss**2)
            one_d = sp.integrate(sp.exp(-2 * x**2 / ww**2) * dens, (x, -sp.oo, sp.oo))
            self.assertEqual(sp.simplify(one_d**2 - 1 / (1 + 4 * ss**2 / ww**2)), 0)
            exact = jitter_mean_retention_2d(s, w)
            self.assertEqual(
                sp.Rational(exact.numerator, exact.denominator), 1 / (1 + 4 * ss**2 / ww**2)
            )
            # independent numerical cross-check (sanity, not a certificate)
            sf, wf = float(s), float(w)
            val = mpmath.quad(
                lambda t: (
                    mpmath.exp(-2 * t * t / wf**2)
                    * mpmath.exp(-t * t / (2 * sf**2))
                    / mpmath.sqrt(2 * mpmath.pi * sf**2)
                ),
                [-mpmath.inf, 0, mpmath.inf],
            )
            self.assertAlmostEqual(float(val**2), float(exact), places=12)
            # Jensen: retention >= exp(-4 s^2/w^2)
            self.assertGreaterEqual(float(exact), float(mpmath.exp(-4 * sf**2 / wf**2)))


class BeamTests(unittest.TestCase):
    @iv_workdps(40)
    def test_single_beam_unique_maximum_and_decay_enclosures(self) -> None:
        P, w0, zr = F(3), F(1, 2), F(1, 3)
        peak = beam_fluence_iv(P, w0, zr, F(0), F(0))
        c = contrast_constant(w0, zr)
        grid = [F(k, 4) for k in range(-6, 7)]
        for z, rho2 in itertools.product(grid, [F(k, 8) for k in range(0, 9)]):
            f = beam_fluence_iv(P, w0, zr, z, rho2)
            if z == 0 and rho2 == 0:
                self.assertTrue(same_value(f, peak))
                continue
            self.assertTrue(certainly_lt(f, peak), (z, rho2))
            dec = peak / (iv_q(1 + z * z / (zr * zr) + 2 * rho2 / (w0 * w0)))
            if rho2 > 0:
                self.assertTrue(certainly_le(f, dec), (z, rho2))
            else:
                self.assertTrue(not_above(f, dec), (z, rho2))
            self.assertGreaterEqual(
                1 + z * z / (zr * zr) + 2 * rho2 / (w0 * w0), 1 + c * (z * z + rho2)
            )
        # exact Lorentzian on the axis
        for z in grid:
            f = beam_fluence_iv(P, w0, zr, z, F(0))
            lor = peak / iv_q(1 + z * z / (zr * zr))
            self.assertTrue(same_value(f, lor))

    @iv_workdps(40)
    def test_superposition_focus_is_unique_maximum(self) -> None:
        P, w0, zr = F(1), F(1, 4), F(1, 2)
        c = contrast_constant(w0, zr)
        rng = random.Random(21)
        for m in (1, 2, 3, 5):
            dirs = UNIT_DIRS[:m]
            focus = total_fluence_iv(P, w0, zr, dirs, (F(0), F(0), F(0)))
            single = beam_fluence_iv(P, w0, zr, F(0), F(0))
            self.assertTrue(same_value(focus, m * single))
            pts = [tuple(F(rng.randint(-12, 12), 8) for _ in range(3)) for _ in range(60)]
            for r in pts:
                if r == (0, 0, 0):
                    continue
                val = total_fluence_iv(P, w0, zr, dirs, r)
                r2 = sum((x * x for x in r), F(0))
                self.assertTrue(certainly_lt(val, focus), r)
                self.assertTrue(not_above(val, focus / iv_q(1 + c * r2)), r)

    @iv_workdps(40)
    def test_far_points_and_attainment_on_axis(self) -> None:
        # M identical beams along the same axis: sum on the axis equals M * Lorentzian exactly
        P, w0, zr = F(2), F(1), F(1, 2)  # zR <= w0/sqrt(2)? c = min(4, 2) = 2 (not 1/zR^2 = 4)
        dirs = [UNIT_DIRS[0]] * 3
        r = (F(1, 2), F(0), F(0))
        val = total_fluence_iv(P, w0, zr, dirs, r)
        peak = beam_fluence_iv(P, w0, zr, F(0), F(0))
        lor = 3 * peak / iv_q(1 + (r[0] / zr) ** 2)
        self.assertTrue(same_value(val, lor))
        # for zR >= w0/sqrt(2), c = 1/zR^2 and the contrast bound is attained on the axis
        zr2 = F(2)
        self.assertEqual(contrast_constant(w0, zr2), 1 / (zr2 * zr2))
        r2v = (F(1), F(0), F(0))
        val2 = total_fluence_iv(P, w0, zr2, [UNIT_DIRS[0]], r2v)
        foc2 = total_fluence_iv(P, w0, zr2, [UNIT_DIRS[0]], (F(0), F(0), F(0)))
        bound = foc2 / iv_q(1 + contrast_constant(w0, zr2) * 1)
        self.assertTrue(same_value(val2, bound))
        # far-away point: fluence tiny but positive
        far = total_fluence_iv(P, w0, zr, UNIT_DIRS[:3], (F(40), F(-30), F(25)))
        self.assertTrue(far.a > 0 and certainly_lt(far, foc2))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            beam_w2(F(0), F(1), F(0))
        with self.assertRaises(ValueError):
            beam_fluence_iv(F(1), F(1), F(1), F(0), F(-1))
        with self.assertRaises(ValueError):
            total_fluence_iv(F(1), F(1), F(1), [(F(1), F(1), F(0))], (F(0), F(0), F(0)))
        with self.assertRaises(ValueError):
            jitter_mean_retention_2d(F(0), F(1))
        with self.assertRaises(ValueError):
            contrast_constant(F(1), F(0))


class ElementaryTests(unittest.TestCase):
    def test_gaussian_envelope_and_half_peak_rayleigh(self) -> None:
        p0, w0, lam = 1.0, 5e-4, 1.55e-6
        z_r = rayleigh_range(w0, lam)
        i_peak = gaussian_axial_irradiance(p0, w0, lam, 0.0)
        i_zr = gaussian_axial_irradiance(p0, w0, lam, z_r)
        self.assertAlmostEqual(i_zr, i_peak / 2.0, places=12)  # float sanity check only
        self.assertLess(gaussian_axial_irradiance(p0, w0, lam, 2.0 * z_r), i_zr)

    def test_multibeam_contrast_and_separation(self) -> None:
        self.assertEqual(multibeam_contrast_ratio(F(8), F(0), F(1, 2)), F(8))
        self.assertEqual(multibeam_contrast_ratio(F(8), F(1, 2), F(1, 2)), F(16))
        self.assertEqual(beam_separation_distance(F(1, 2000), F(2), F(2, 5)), F(1, 200))

    def test_pointing_tolerance(self) -> None:
        w, eta = 1e-3, 0.8
        d_max = max_pointing_offset_for_retention(w, eta)
        phi_tot = pointing_jitter_fluence(10.0, w, [d_max, -d_max, d_max / 2.0, 0.0])
        self.assertGreaterEqual(phi_tot, 4.0 * 10.0 * eta - 1e-12)
        self.assertLessEqual(phi_tot, 4.0 * 10.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            rayleigh_range(0.0, 1.5e-6)
        with self.assertRaises(ValueError):
            multibeam_contrast_ratio(F(1, 2), F(0), F(1))
        with self.assertRaises(ValueError):
            max_pointing_offset_for_retention(1e-3, 1.0)


def iv_q(x: F):
    from mpmath import iv

    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


if __name__ == "__main__":
    unittest.main()
