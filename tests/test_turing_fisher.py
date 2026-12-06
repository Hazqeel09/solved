"""Tests for solved.turing_fisher against independent oracles.

Oracles used: sympy real-root isolation of the determinant polynomial (not the closed-form
discriminant criterion), sympy symbolic differentiation of the exponential travelling profile,
sympy calculus for the minimum of c(l), and exhaustive grids of small rational parameters.
"""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

import sympy as sp
from mpmath import iv

from solved.turing_fisher import (
    kpp_decay_rates,
    kpp_has_positive_decay_rate,
    kpp_min_speed_interval,
    kpp_speed_for_rate,
    positive_eigenvalue_exact,
    turing_critical_wavenumber_sq,
    turing_det_poly,
    turing_onset_exact,
)

Q = sp.Symbol("q")


def sympy_onset(du, dv, a, b, c, d) -> bool:
    """Oracle: the quadratic in q takes a negative value on q > 0 iff it has two distinct
    positive real roots (it is positive at q = 0 and tends to +infinity)."""
    poly = sp.Poly(
        sp.Rational(du) * sp.Rational(dv) * Q**2
        - (sp.Rational(dv) * sp.Rational(a) + sp.Rational(du) * sp.Rational(d)) * Q
        + (sp.Rational(a) * sp.Rational(d) - sp.Rational(b) * sp.Rational(c)),
        Q,
    )
    roots = {r for r in sp.real_roots(poly) if r > 0}
    return len(roots) >= 2


def sympy_has_positive_root(diff_d, growth_r, speed) -> bool:
    lam = sp.Symbol("lam")
    poly = sp.Poly(
        sp.Rational(diff_d) * lam**2 - sp.Rational(speed) * lam + sp.Rational(growth_r), lam
    )
    return any(r > 0 for r in sp.real_roots(poly))


class TuringTests(unittest.TestCase):
    def test_equal_diffusion_never_unstable(self) -> None:
        # Stable homogeneous state: tr = -2 < 0, det = 1 > 0.
        a, b, c, d = Fraction(1), Fraction(-2), Fraction(2), Fraction(-3)
        for diff in (Fraction(0), Fraction(1, 3), Fraction(2), Fraction(50)):
            for q in (Fraction(0), Fraction(1, 2), Fraction(3), Fraction(10), Fraction(1000)):
                self.assertGreater(turing_det_poly(diff, diff, a, b, c, d, q), 0)
                self.assertFalse(positive_eigenvalue_exact(diff, diff, a, b, c, d, q))

    def test_onset_agrees_with_root_isolation_on_grid(self) -> None:
        values = [Fraction(n, 2) for n in (-4, -1, 1, 3, 4)]
        count_true = count_false = 0
        for a, d in itertools.product(values, repeat=2):
            for b, c in (
                (Fraction(-2), Fraction(2)),
                (Fraction(-1), Fraction(3)),
                (Fraction(1, 2), Fraction(-6)),
            ):
                if a * d - b * c <= 0:
                    continue
                for du, dv in ((1, 1), (1, 3), (1, 20), (2, 5), (5, 2), (1, 40)):
                    du_f, dv_f = Fraction(du), Fraction(dv)
                    pred = turing_onset_exact(du_f, dv_f, a, b, c, d)
                    self.assertEqual(pred, sympy_onset(du_f, dv_f, a, b, c, d))
                    count_true += pred
                    count_false += not pred
        self.assertGreater(count_true, 5)
        self.assertGreater(count_false, 5)

    def test_onset_boundary_is_not_unstable(self) -> None:
        # Boundary S^2 = 4 Du Dv det: Du=1, Dv=4, a=1, d=0 -> S=4; det = -b*c = 1 -> 16 = 4*4*1.
        du, dv = Fraction(1), Fraction(4)
        a, b, c, d = Fraction(1), Fraction(-1), Fraction(1), Fraction(0)
        s = dv * a + du * d
        self.assertEqual(s * s, 4 * du * dv * (a * d - b * c))
        self.assertFalse(turing_onset_exact(du, dv, a, b, c, d))
        qc = turing_critical_wavenumber_sq(du, dv, a, d)
        self.assertEqual(turing_det_poly(du, dv, a, b, c, d, qc), 0)
        self.assertFalse(sympy_onset(du, dv, a, b, c, d))

    def test_critical_wavenumber_is_unique_minimizer(self) -> None:
        a, b, c, d = Fraction(1), Fraction(-2), Fraction(2), Fraction(-3)
        du, dv = Fraction(1), Fraction(20)
        qc = turing_critical_wavenumber_sq(du, dv, a, d)
        self.assertEqual(qc, Fraction(17, 40))
        h_min = turing_det_poly(du, dv, a, b, c, d, qc)
        self.assertLess(h_min, 0)
        # exact completing the square: h(q) = h(qc) + Du*Dv*(q - qc)^2
        rng = random.Random(7)
        for _ in range(200):
            q = Fraction(rng.randint(0, 400), rng.randint(1, 40))
            self.assertEqual(
                turing_det_poly(du, dv, a, b, c, d, q), h_min + du * dv * (q - qc) ** 2
            )
            if q != qc:
                self.assertGreater(turing_det_poly(du, dv, a, b, c, d, q), h_min)

    def test_negative_determinant_gives_positive_eigenvalue(self) -> None:
        a, b, c, d = Fraction(1), Fraction(-2), Fraction(2), Fraction(-3)
        du, dv = Fraction(1), Fraction(20)
        lam = sp.Symbol("lam")
        for q in (Fraction(1, 4), Fraction(17, 40), Fraction(1, 2)):
            det = turing_det_poly(du, dv, a, b, c, d, q)
            self.assertLess(det, 0)
            self.assertTrue(positive_eigenvalue_exact(du, dv, a, b, c, d, q))
            # Oracle: eigenvalues of the actual matrix [[a - du q, b], [c, d - dv q]].
            m = sp.Matrix(
                [
                    [sp.Rational(a - du * q), sp.Rational(b)],
                    [sp.Rational(c), sp.Rational(d - dv * q)],
                ]
            )
            eigs = list(m.eigenvals())
            self.assertTrue(any(e.is_positive for e in eigs))
            self.assertEqual(
                sp.expand((m.charpoly(lam).as_expr()) - (lam**2 - m.trace() * lam + m.det())), 0
            )
        # q large: the mode is damped
        self.assertFalse(positive_eigenvalue_exact(du, dv, a, b, c, d, Fraction(100)))

    def test_input_validation(self) -> None:
        one = Fraction(1)
        with self.assertRaises(ValueError):
            turing_det_poly(-one, one, one, one, one, one, one)
        with self.assertRaises(ValueError):
            turing_det_poly(one, one, one, one, one, one, -one)
        with self.assertRaises(ValueError):
            turing_critical_wavenumber_sq(Fraction(0), one, one, one)
        with self.assertRaises(ValueError):
            turing_onset_exact(one, one, Fraction(-1), Fraction(1), Fraction(1), Fraction(-1))


class FisherKppLinearTests(unittest.TestCase):
    def test_pde_residual_of_exponential_profile(self) -> None:
        x, t, lam, c, dd, r = sp.symbols("x t lam c D r")
        u = sp.exp(-lam * (x - c * t))
        residual = sp.diff(u, t) - dd * sp.diff(u, x, 2) - r * u
        self.assertEqual(sp.simplify(residual - (lam * c - dd * lam**2 - r) * u), 0)

    def test_positive_decay_rate_iff_speed_at_least_critical(self) -> None:
        for dd, r in (
            (Fraction(1), Fraction(1)),
            (Fraction(1, 2), Fraction(8)),
            (Fraction(3), Fraction(1, 12)),
            (Fraction(2), Fraction(2)),
        ):
            cstar = kpp_min_speed_interval(dd, r)
            for c in (Fraction(k, 4) for k in range(-8, 40)):
                pred = kpp_has_positive_decay_rate(dd, r, c)
                self.assertEqual(pred, sympy_has_positive_root(dd, r, c), (dd, r, c))
                # interval enclosure agrees whenever the comparison is decided
                civ = iv.mpf(c.numerator) / iv.mpf(c.denominator)
                if civ.a > cstar.b:
                    self.assertTrue(pred)
                if civ.b < cstar.a:
                    self.assertFalse(pred)

    def test_double_root_at_critical_speed(self) -> None:
        # D = 1, r = 4: c* = 4, double root lam = 2.
        dd, r, c = Fraction(1), Fraction(4), Fraction(4)
        self.assertTrue(kpp_has_positive_decay_rate(dd, r, c))
        self.assertFalse(kpp_has_positive_decay_rate(dd, r, c - Fraction(1, 1000)))
        lo, hi = kpp_decay_rates(dd, r, c)
        self.assertTrue(lo.a <= 2 <= lo.b and hi.a <= 2 <= hi.b)
        self.assertIsNone(kpp_decay_rates(dd, r, c - 1))

    def test_speed_function_has_minimum_at_sqrt_r_over_d(self) -> None:
        lam = sp.Symbol("lam", positive=True)
        dd, r = sp.Rational(3, 2), sp.Rational(8, 3)
        cfun = (dd * lam**2 + r) / lam
        crit = sp.solve(sp.diff(cfun, lam), lam)
        self.assertEqual(crit, [sp.sqrt(r / dd)])
        self.assertEqual(sp.simplify(cfun.subs(lam, crit[0]) - 2 * sp.sqrt(dd * r)), 0)
        # exact rational scan: c(l) >= c* with strict inequality away from sqrt(r/D)
        dd_f, r_f = Fraction(3, 2), Fraction(8, 3)
        cstar = kpp_min_speed_interval(dd_f, r_f)
        rng = random.Random(11)
        for _ in range(300):
            lam_f = Fraction(rng.randint(1, 500), rng.randint(1, 100))
            speed = kpp_speed_for_rate(dd_f, r_f, lam_f)
            iv_speed = iv.mpf(speed.numerator) / iv.mpf(speed.denominator)
            self.assertGreaterEqual(iv_speed.b, cstar.a)
            self.assertTrue(kpp_has_positive_decay_rate(dd_f, r_f, speed))

    def test_scaling_monotonicity(self) -> None:
        base = kpp_min_speed_interval(Fraction(1), Fraction(1))
        more_d = kpp_min_speed_interval(Fraction(2), Fraction(1))
        more_r = kpp_min_speed_interval(Fraction(1), Fraction(2))
        self.assertGreater(more_d.a, base.b)
        self.assertGreater(more_r.a, base.b)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            kpp_has_positive_decay_rate(Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            kpp_min_speed_interval(Fraction(1), Fraction(-1))
        with self.assertRaises(ValueError):
            kpp_speed_for_rate(Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            kpp_decay_rates(Fraction(1), Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
