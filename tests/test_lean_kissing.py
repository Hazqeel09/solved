"""Tests of the Delsarte/addition-theorem data emitter (solved/lean_kissing.py)."""

import unittest

from sympy import Poly, Rational, expand, legendre, symbols

from scripts.lean_kissing import TARGET
from solved.lean_kissing import DEGREES, delsarte_certificate, harmonics, render, t, x, y, z

X, Y, Z = symbols("X Y Z", real=True)


class AdditionTheorem(unittest.TestCase):
    def test_identity_and_positivity(self):
        for k in DEGREES:
            pairs = harmonics(k)
            self.assertEqual(len(pairs), 2 * k + 1)
            lhs = sum(c * h * h.subs({x: X, y: Y, z: Z}, simultaneous=True) for h, c in pairs)
            d = x * X + y * Y + z * Z
            rhs = sum(
                co * d**j * ((x**2 + y**2 + z**2) * (X**2 + Y**2 + Z**2)) ** Rational(k - j, 2)
                for (j,), co in Poly(legendre(k, t), t).terms()
            )
            self.assertEqual(expand(lhs - rhs), 0)
            self.assertTrue(all(c > 0 for _, c in pairs))

    def test_harmonic(self):
        for k in DEGREES:
            for h, _ in harmonics(k):
                lap = h.diff(x, 2) + h.diff(y, 2) + h.diff(z, 2)
                self.assertEqual(expand(lap), 0)


class Certificate(unittest.TestCase):
    def test_delsarte_bound(self):
        cs, bound = delsarte_certificate()
        self.assertEqual(cs[0], Rational(22405, 98304))
        self.assertTrue(all(c > 0 for c in cs))
        self.assertEqual(bound, Rational(59535, 4481))
        self.assertLess(bound, 14)
        self.assertGreater(bound, 13)  # the LP value in degree 5 is 93/7 > 13


class Generated(unittest.TestCase):
    def test_file_is_current(self):
        self.assertEqual(TARGET.read_text(), render())


if __name__ == "__main__":
    unittest.main()
