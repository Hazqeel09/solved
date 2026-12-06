"""Tests for Minnaert resonance and Leslie stage-structured R0 with independent oracles."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction as F

import mpmath as mp
import sympy as sp

from solved.bubble_stage import (
    cavity_magnification,
    euler_lotka_root_bracket,
    euler_lotka_value,
    leslie_r0,
    magnification_squared,
    minnaert_constant,
    minnaert_frequency_from_stiffness,
    minnaert_sweep_band,
    r0_elasticities,
    survival_elasticity_ratio,
)


def _solve(a: list[list[F]], b: list[F]) -> list[F]:
    """Exact Gauss-Jordan elimination (independent oracle helper)."""
    n = len(a)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c], strict=True)]
    return [m[i][n] for i in range(n)]


def next_generation_r0(survivals: list[F], s_a: F, fec: F) -> F:
    """R0 from the stage matrix: transitions U (m juveniles then one adult), fertility only from
    the adult stage; R0 = (F (I-U)^{-1})_{adult,juvenile1} entry-wise, computed exactly."""
    m = len(survivals)
    n = m + 1
    u = [[F(0)] * n for _ in range(n)]
    for j, s in enumerate(survivals):
        u[j + 1][j] = s  # stage j -> stage j+1 (last juvenile -> adult)
    u[m][m] = s_a
    ima = [[(F(1) if i == j else F(0)) - u[i][j] for j in range(n)] for i in range(n)]
    e0 = [F(1)] + [F(0)] * m  # newborn in stage 0
    expected_time = _solve(ima, e0)  # N e0: expected time spent per stage
    return fec * expected_time[m]


class MinnaertTests(unittest.TestCase):
    @mp.workdps(30)
    def test_constant_and_stiffness_derivation(self) -> None:
        g, p0, rho, r = 1.4, 101325.0, 998.0, 1e-3
        cm = minnaert_constant(g, p0, rho)
        self.assertAlmostEqual(minnaert_frequency_from_stiffness(g, p0, rho, r) * r, cm, places=9)
        # oracle: differentiate the polytropic pressure numerically, build k from it
        p = lambda x: p0 * (1 + x / mp.mpf(r)) ** (-3 * g)  # noqa: E731
        dp = mp.diff(p, 0)
        self.assertLess(abs(dp / (-3 * g * p0 / r) - 1), mp.mpf("1e-15"))
        force = lambda x: 4 * mp.pi * (r + x) ** 2 * (p(x) - p0)  # noqa: E731
        k = -mp.diff(force, 0)
        f = mp.sqrt(k / (4 * mp.pi * rho * r**3)) / (2 * mp.pi)
        self.assertLess(abs(f * r / cm - 1), mp.mpf("1e-14"))

    def test_air_in_water_sanity(self) -> None:
        # non-certificate sanity: f R ~ 3.26 m/s for air in water at 1 atm (Minnaert 1933)
        self.assertAlmostEqual(minnaert_constant(1.4, 101325.0, 998.0), 3.26, delta=0.03)

    def test_sweep_band(self) -> None:
        lo, hi = minnaert_sweep_band(1.4, 1e5, 1000.0, 1e-3, 4e-3)
        cm = minnaert_constant(1.4, 1e5, 1000.0)
        self.assertAlmostEqual(lo, cm / 4e-3)
        self.assertAlmostEqual(hi, cm / 1e-3)
        self.assertEqual(
            minnaert_sweep_band(1.4, 1e5, 1000.0, 2e-3, 2e-3)[0],
            minnaert_sweep_band(1.4, 1e5, 1000.0, 2e-3, 2e-3)[1],
        )
        for bad in ((0.0, 1.0), (2.0, 1.0), (-1.0, 1.0)):
            with self.assertRaises(ValueError):
                minnaert_sweep_band(1.4, 1e5, 1000.0, *bad)
        for args in ((0, 1, 1), (1, 0, 1), (1, 1, -1)):
            with self.assertRaises(ValueError):
                minnaert_constant(*args)

    def test_magnification_against_oscillator_response(self) -> None:
        # Oracle: steady state of x'' + 2 zeta x' + x = cos(r t) is X = 1/(1 - r^2 + 2 i zeta r);
        # |X|^2 is computed from the real and imaginary parts of the response X.
        rng = random.Random(7)
        for _ in range(50):
            r = F(rng.randint(1, 60), rng.randint(1, 20))
            z = F(rng.randint(1, 30), 50)
            re, im = 1 - r * r, 2 * z * r
            self.assertEqual(magnification_squared(r, z), re * re + im * im)
            h = cavity_magnification(float(r), float(z))
            self.assertAlmostEqual(h * h * float(magnification_squared(r, z)), 1.0, places=9)
            # the safety bound for r >= k > 1
            k = F(rng.randint(11, 40), 10)
            if r >= k:
                # exact: radicand >= (k^2 - 1)^2, hence H <= 1/(k^2 - 1)
                self.assertGreaterEqual(magnification_squared(r, z), (k**2 - 1) ** 2)
        self.assertAlmostEqual(cavity_magnification(1.0, 0.05), 10.0)
        with self.assertRaises(ValueError):
            cavity_magnification(0.0, 0.1)
        with self.assertRaises(ValueError):
            magnification_squared(F(1), F(0))

    def test_peak_is_not_at_resonance(self) -> None:
        # boundary: H(1) = 1/(2 zeta) is NOT the maximum for small zeta
        z = 0.1
        self.assertGreater(
            cavity_magnification(math.sqrt(1 - 2 * z * z), z), cavity_magnification(1.0, z)
        )


class LeslieTests(unittest.TestCase):
    def test_r0_matches_next_generation_matrix(self) -> None:
        rng = random.Random(11)
        for _ in range(40):
            m = rng.randint(1, 4)
            sv = [F(rng.randint(1, 10), 10) for _ in range(m)]
            s_a = F(rng.randint(0, 9), 10)
            fec = F(rng.randint(1, 30), 7)
            self.assertEqual(leslie_r0(sv, s_a, fec), next_generation_r0(sv, s_a, fec))

    def test_r0_geometric_partial_sums(self) -> None:
        sv, s_a, fec = [F(1, 2), F(3, 4)], F(2, 3), F(5)
        r0 = leslie_r0(sv, s_a, fec)
        n = 40
        part = sum(fec * sv[0] * sv[1] * s_a**t for t in range(n))
        tail = fec * sv[0] * sv[1] * s_a**n / (1 - s_a)
        self.assertEqual(part + tail, r0)

    def test_juvenile_scaling_and_threshold(self) -> None:
        sv, s_a, fec = [F(1, 2), F(1, 3), F(3, 4)], F(1, 2), F(8)
        base = leslie_r0(sv, s_a, fec)
        for j in range(3):
            for mu in (F(0), F(1, 4), F(1)):
                new = sv[:]
                new[j] *= 1 - mu
                if mu == 1:
                    with self.assertRaises(ValueError):  # zero survival is outside the domain
                        leslie_r0(new, s_a, fec)
                else:
                    self.assertEqual(leslie_r0(new, s_a, fec), (1 - mu) * base)
        # threshold equivalence R0 < 1 <-> F prod s < 1 - s_A
        self.assertEqual(leslie_r0([F(1, 2)], F(1, 2), F(1, 2)) < 1, F(1, 4) < F(1, 2))
        self.assertEqual(leslie_r0([F(1)], F(1, 2), F(1, 2)), 1)  # boundary R0 = 1

    def test_no_juvenile_stages(self) -> None:
        # m = 0: only adults, R0 = F / (1 - s_A); matches the 1-stage next-generation matrix
        self.assertEqual(leslie_r0([], F(1, 2), F(3)), F(6))
        self.assertEqual(next_generation_r0([], F(1, 2), F(3)), F(6))

    def test_invalid_inputs(self) -> None:
        for args in (
            ([F(1, 2)], F(1), F(1)),
            ([F(1, 2)], F(-1, 2), F(1)),
            ([F(1, 2)], F(1, 2), F(0)),
            ([F(3, 2)], F(1, 2), F(1)),
        ):
            with self.assertRaises(ValueError):
                leslie_r0(*args)

    def test_elasticities_symbolic(self) -> None:
        f, s, a = sp.symbols("f s a", positive=True)
        r0 = f * s / (1 - a)
        e_j = sp.simplify(s / r0 * sp.diff(r0, s))
        e_a = sp.simplify(a / r0 * sp.diff(r0, a))
        self.assertEqual(e_j, 1)
        self.assertEqual(sp.simplify(e_a - a / (1 - a)), 0)
        for sa in (F(1, 10), F(1, 3), F(1, 2), F(2, 3), F(9, 10)):
            ej, ea = r0_elasticities(sa)
            self.assertEqual((ej, ea), (1, sa / (1 - sa)))
            self.assertEqual(
                (ea < ej, ea == ej, ea > ej), (sa < F(1, 2), sa == F(1, 2), sa > F(1, 2))
            )
            self.assertEqual(survival_elasticity_ratio(sa)[2], (1 - sa) / sa)
        for bad in (F(0), F(1), F(-1, 2)):
            with self.assertRaises(ValueError):
                survival_elasticity_ratio(bad)

    def test_euler_lotka_root_and_sign_law(self) -> None:
        rng = random.Random(3)
        for _ in range(25):
            n = rng.randint(1, 5)
            c = [F(rng.randint(0, 6), rng.randint(1, 4)) for _ in range(n)]
            if not any(c):
                c[rng.randrange(n)] = F(1, 3)
            lo, hi = euler_lotka_root_bracket(c, 50)
            self.assertGreaterEqual(euler_lotka_value(c, lo), 1)
            self.assertLessEqual(euler_lotka_value(c, hi), 1)
            self.assertLess(hi - lo, F(1, 10**9) * (sum(c) + 2))
            r0 = euler_lotka_value(c, F(1))
            if r0 > 1:
                self.assertGreater(lo, 1 - F(1, 10**8))
            if r0 < 1:
                self.assertLess(lo, 1)
            # strict monotonicity on a grid
            grid = [F(k, 4) for k in range(1, 20)]
            vals = [euler_lotka_value(c, x) for x in grid]
            self.assertTrue(all(a > b for a, b in zip(vals, vals[1:], strict=False)))

    def test_leslie_matrix_eigenvalue_matches_root(self) -> None:
        # Non-certificate sanity (float): power iteration on an age-structured Leslie matrix has
        # growth rate equal to the Euler-Lotka root with c_a = f_a * prod_{b<a} s_b.
        fert = [0.0, 1.5, 2.0]
        surv = [0.6, 0.5]
        lam = 1.0
        vec = [1.0, 1.0, 1.0]
        for _ in range(500):
            new = [sum(f * v for f, v in zip(fert, vec, strict=True))]
            new += [surv[i] * vec[i] for i in range(2)]
            lam = sum(new) / sum(vec)
            vec = [x / sum(new) for x in new]
        c = [F(0), F(3, 2) * F(3, 5), F(2) * F(3, 5) * F(1, 2)]
        lo, hi = euler_lotka_root_bracket(c, 60)
        # Leslie convention: fertilities counted at the age of the parent, offspring at age 0;
        # Phi uses c_a lambda^{-(a+1)} with a = index, so ages are shifted by one.
        self.assertAlmostEqual(lam, float(lo + hi) / 2, delta=1e-6)

    def test_euler_lotka_invalid(self) -> None:
        for bad in ([], [F(0)], [F(-1), F(1)]):
            with self.assertRaises(ValueError):
                euler_lotka_root_bracket(bad)
        with self.assertRaises(ValueError):
            euler_lotka_value([F(1)], F(0))


if __name__ == "__main__":
    unittest.main()
