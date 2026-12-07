"""Tests of the exact certificate data for the kissing number 12 in dimension 3."""

import unittest
from fractions import Fraction as F

import numpy as np
from sympy import Poly, Rational, expand, legendre, symbols

from solved import kissing_three as K

t = symbols("t")


def to_sympy(p):
    return Poly([Rational(c.numerator, c.denominator) for c in reversed(p)], t)


def no_root_and_positive(p, a, b):
    """Sturm-based independent check: `p` has no real root in [a, b] and p(a) > 0."""
    sp = to_sympy(p)
    return sp.count_roots(
        Rational(a.numerator, a.denominator), Rational(b.numerator, b.denominator)
    ) == 0 and (K.peval(p, a) > 0)


class ExactArithmetic(unittest.TestCase):
    def test_verify_all(self):
        out = K.verify_all()
        self.assertLess(out["N_bound"], 13)
        self.assertGreater(out["N_bound"], 12)
        self.assertEqual(out["R"], F(12303, 10000) - K.f_at_one())

    def test_legendre_and_f_against_sympy(self):
        for k in range(10):
            self.assertEqual(to_sympy(K.legendre(k)), Poly(legendre(k, t), t))
        want = sum(
            Rational(c.numerator, c.denominator) * legendre(k, t) for k, c in K.COEFFS.items()
        )
        self.assertEqual(to_sympy(K.f_poly()), Poly(expand(want), t))

    def test_value_at_one_and_minus_one(self):
        f = K.f_poly()
        self.assertEqual(K.peval(f, F(1)), K.f_at_one())
        self.assertAlmostEqual(float(K.peval(f, F(-1))), 0.2299806, places=7)
        self.assertLess(K.peval(f, F(-1)) + K.f_at_one(), K.B)

    def test_sturm_cross_check(self):
        # strictly positive polynomials: no root in the interval and positive at the left end
        self.assertTrue(no_root_and_positive(K.noncap_poly(), K.LO_NEG, F(1, 2)))
        self.assertTrue(no_root_and_positive(K.one_poly(), K.LO, F(1)))
        self.assertTrue(no_root_and_positive(K.gprime_poly(), K.LO, K.HI_TWO))
        self.assertTrue(no_root_and_positive(K.majorant_poly(), K.LO, F(1)))

    def test_float_cross_check(self):
        xs = np.linspace(float(K.LO_NEG), 0.5, 20001)
        fp = np.polynomial.polynomial.polyval(xs, [float(c) for c in K.f_poly()])
        self.assertLess(fp.max(), -1e-6)
        taus = np.linspace(float(K.LO), 1.0, 20001)
        gp = np.polynomial.polynomial.polyval(taus, [float(c) for c in K.g_poly()])
        self.assertLess(gp.max(), float(K.R_bound()))
        phi = float(K.ALPHA) + float(K.BETA) * taus + float(K.GAMMA) * taus**2
        self.assertGreater((phi - gp).min(), 0)

    def test_negative_controls(self):
        # a smaller B breaks the one-point certificate: f(-1) = 0.22998 > 1.2299 - f(1)
        old = K.B
        try:
            K.B = F(12299, 10000)
            with self.assertRaises(ValueError):
                K.positive_cert(K.one_poly(), K.LO, F(1))
        finally:
            K.B = old
        # an unshifted c0 (the paper's) leaves f <= 0 with a margin of only 7.5e-8
        paper = dict(K.COEFFS)
        paper[0] = F(9465869, 10**8)
        top = K.peval(K.f_poly(paper), F(-7071, 10000))
        self.assertGreater(top, -F(1, 10**4))
        # Bernstein certificates detect a wrong sign
        self.assertFalse(
            all(
                c >= 0
                for c in K.bernstein_coeffs(K.pscale(K.noncap_poly(), F(-1)), K.LO_NEG, F(1, 2))
            )
        )

    def test_majorant_tail(self):
        # convexity of the three-point bound in S: both endpoints suffice; sqrt 6 < S_HI
        self.assertGreater(K.S_HI**2, 6)
        self.assertLessEqual(K.three_value(K.S_LO), K.R_bound())
        self.assertLessEqual(K.three_value(K.S_HI), K.R_bound())
        mid = (K.S_LO + K.S_HI) / 2
        self.assertLessEqual(K.three_value(mid), K.R_bound())


class TwoPointGrid(unittest.TestCase):
    def test_rows(self):
        rows = K.two_grid()
        self.assertEqual(len(rows), 40)
        gp = K.g_poly()
        R = K.R_bound()
        for a, b, c in rows:
            self.assertGreaterEqual(K.q2(a, c), F(3, 4))
            self.assertLessEqual(K.peval(gp, b) + K.peval(gp, c), R)

    def test_true_maximum_below_bound(self):
        # brute force over the ellipse region: independent of the grid
        taus = np.linspace(float(K.LO), 1.0, 1501)
        g = lambda x: np.polynomial.polynomial.polyval(x, [float(c) for c in K.g_poly()])  # noqa: E731
        a, b = np.meshgrid(taus, taus, indexing="ij")
        ok = a * a - a * b + b * b <= 0.75
        best = np.where(ok, g(a) + g(b), -9).max()
        self.assertLess(best, float(K.R_bound()))
        self.assertGreater(best, 0.2)  # the region is nonempty and the bound is not vacuous


class GeometryOracle(unittest.TestCase):
    """Random kissing-type configurations obey the two- and three-point inequalities used."""

    def test_pair_and_triple_inequalities(self):
        rng = np.random.default_rng(7)
        x = np.array([0.0, 0.0, 1.0])
        pairs = triples = 0
        for _ in range(60):
            n = 20000
            ang = rng.uniform(0, np.pi / 4, (n, 3))
            ph = rng.uniform(0, 2 * np.pi, (n, 3))
            Y = np.stack([np.sin(ang) * np.cos(ph), np.sin(ang) * np.sin(ph), -np.cos(ang)], -1)
            tau = -(Y @ x)
            G = np.einsum("nia,nja->nij", Y, Y)
            ok2 = G[:, 0, 1] <= 0.5
            a, b = tau[ok2, 0], tau[ok2, 1]
            self.assertTrue((a * a - a * b + b * b <= 0.75 + 1e-12).all())
            pairs += int(ok2.sum())
            ok3 = ok2 & (G[:, 1, 2] <= 0.5) & (G[:, 0, 2] <= 0.5)
            s = tau[ok3]
            Q = (s**2).sum(1) - s.sum(1) ** 2 / 4
            self.assertTrue((Q <= 0.5 + 1e-12).all())
            triples += int(ok3.sum())
        self.assertGreater(pairs, 1000)
        self.assertGreater(triples, 100)

    def test_gram_identity(self):
        from sympy import Matrix, symbols

        a, b, c = symbols("a b c")
        h = Rational(1, 2)
        G = Matrix([[1, -a, -b, -c], [-a, 1, h, h], [-b, h, 1, h], [-c, h, h, 1]])
        Q = a**2 + b**2 + c**2 - (a + b + c) ** 2 / 4
        self.assertEqual(expand(G.det() - (h - Q)), 0)

    def test_four_in_cap_impossible_numerically(self):
        # four unit vectors with tau > 1/sqrt 2 always contain a pair with inner product > 1/2
        rng = np.random.default_rng(11)
        for _ in range(200):
            n = 5000
            ang = rng.uniform(0, np.pi / 4, (n, 4))
            ph = rng.uniform(0, 2 * np.pi, (n, 4))
            Y = np.stack([np.sin(ang) * np.cos(ph), np.sin(ang) * np.sin(ph), -np.cos(ang)], -1)
            G = np.einsum("nia,nja->nij", Y, Y)
            iu = np.triu_indices(4, 1)
            self.assertTrue((G[:, iu[0], iu[1]].max(axis=1) > 0.5).all())


class GeneratedLean(unittest.TestCase):
    def test_numeric_file_is_current(self):
        from scripts.lean_kissing_three import TARGET

        self.assertEqual(TARGET.read_text(), K.render_numeric())


if __name__ == "__main__":
    unittest.main()
