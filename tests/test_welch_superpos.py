"""Tests for Welch coherence bound, simplex attainment, Gershgorin frame bound, capacity cap.

Oracles: exact Fraction arithmetic on explicit rational unit vectors (seeded random), an
independent sympy construction of the regular simplex in R^d, and exact Gram matrices.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

import sympy

from solved.welch_superpos import (
    coherence_frame_bound,
    gram_coherence_stats,
    gram_off_diagonal_squares,
    is_unit,
    max_features_under_coherence,
    rational_unit_vector,
    regular_simplex_gram,
    welch_bound_sq,
)


def _random_unit_vectors(rng: random.Random, n: int, dim: int) -> list[list[Fraction]]:
    out = []
    for _ in range(n):
        params = [Fraction(rng.randint(-6, 6), rng.randint(1, 5)) for _ in range(dim - 1)]
        out.append(rational_unit_vector(params))
    return out


def _sympy_simplex(d: int) -> list[sympy.Matrix]:
    """Regular simplex in R^d built independently: centred basis of R^{d+1}, projected onto an
    orthonormal basis of the sum-zero hyperplane (Gram-Schmidt), scaled to unit length."""
    n = d + 1
    ones = sympy.Matrix([1] * n)
    basis = [sympy.Matrix([1 if k == i else 0 for k in range(n)]) - ones / n for i in range(n)]
    diffs = [
        sympy.Matrix([1 if k == j else -1 if k == j + 1 else 0 for k in range(n)]) for j in range(d)
    ]
    hyper = sympy.GramSchmidt(diffs, True)
    scale = sympy.sqrt(sympy.Rational(n, d))
    return [sympy.Matrix([sympy.simplify(scale * (u.T * q)[0]) for q in hyper]) for u in basis]


class WelchBoundTests(unittest.TestCase):
    def test_welch_inequality_random_rational_unit_vectors(self) -> None:
        rng = random.Random(20261206)
        for _ in range(60):
            dim = rng.randint(2, 4)
            n = rng.randint(2, 9)
            vecs = _random_unit_vectors(rng, n, dim)
            self.assertTrue(all(is_unit(v) for v in vecs))
            off, mx = gram_coherence_stats(vecs)
            self.assertGreaterEqual(off, Fraction(n * (n - dim), dim))
            self.assertGreaterEqual(off + n, Fraction(n * n, dim))
            self.assertGreaterEqual(mx, welch_bound_sq(dim, n))

    def test_attained_by_regular_simplex_gram(self) -> None:
        for d in range(1, 9):
            gram = regular_simplex_gram(d)
            off, mx = gram_off_diagonal_squares(gram)
            n = d + 1
            self.assertEqual(off, Fraction(n * (n - d), d))
            self.assertEqual(mx, welch_bound_sq(d, n))
            self.assertEqual(mx, Fraction(1, d * d))

    def test_sympy_explicit_simplex_in_R_d(self) -> None:
        for d in (2, 3, 4):
            vs = _sympy_simplex(d)
            self.assertEqual(len(vs), d + 1)
            for i, u in enumerate(vs):
                self.assertEqual(len(u), d)
                for j, w in enumerate(vs):
                    ip = sympy.simplify((u.T * w)[0])
                    self.assertEqual(ip, 1 if i == j else sympy.Rational(-1, d))

    def test_boundary_cases(self) -> None:
        # n = d: orthonormal basis attains the trivial bound 0
        eye = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
        off, mx = gram_coherence_stats(eye)
        self.assertEqual((off, mx), (0, 0))
        self.assertEqual(welch_bound_sq(3, 3), 0)
        # d = 1, n = 2: vectors +-1, bound 1 attained
        self.assertEqual(welch_bound_sq(1, 2), 1)
        self.assertEqual(gram_coherence_stats([[Fraction(1)], [Fraction(-1)]])[1], 1)
        # slack: unit vectors at rational angles in R^2, four of them
        vecs = [
            [Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1)],
            [Fraction(3, 5), Fraction(4, 5)],
            [Fraction(-4, 5), Fraction(3, 5)],
        ]
        self.assertGreater(gram_coherence_stats(vecs)[1], welch_bound_sq(2, 4))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            welch_bound_sq(0, 2)
        with self.assertRaises(ValueError):
            welch_bound_sq(2, 1)
        with self.assertRaises(ValueError):
            gram_coherence_stats([[Fraction(1)]])
        with self.assertRaises(ValueError):
            gram_coherence_stats([[Fraction(1), Fraction(0)], [Fraction(1)]])
        with self.assertRaises(ValueError):
            regular_simplex_gram(0)
        with self.assertRaises(ValueError):
            gram_off_diagonal_squares([[Fraction(1)]])
        with self.assertRaises(ValueError):
            rational_unit_vector([])


class GershgorinFrameBoundTests(unittest.TestCase):
    def test_lower_frame_bound_random(self) -> None:
        rng = random.Random(7)
        for _ in range(60):
            dim = rng.randint(2, 4)
            k = rng.randint(1, 5)
            vecs = _random_unit_vectors(rng, k, dim)
            x = [Fraction(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(k)]
            bound, actual = coherence_frame_bound(vecs, x)
            self.assertLessEqual(bound, actual)

    def test_bound_attained_for_two_vectors(self) -> None:
        # k = 2, v1 = (1,0), v2 = (3/5,4/5): mu = 3/5, x = (1,-1) gives 2 - 2 mu exactly
        vecs = [[Fraction(1), Fraction(0)], [Fraction(3, 5), Fraction(4, 5)]]
        bound, actual = coherence_frame_bound(vecs, [Fraction(1), Fraction(-1)])
        self.assertEqual(bound, actual)
        self.assertEqual(actual, Fraction(4, 5))

    def test_vacuous_when_coherence_large(self) -> None:
        vecs = [_ for _ in ([Fraction(1)], [Fraction(1)], [Fraction(1)])]
        bound, actual = coherence_frame_bound(vecs, [Fraction(1), Fraction(-1), Fraction(0)])
        self.assertLess(bound, 0)
        self.assertEqual(actual, 0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            coherence_frame_bound([[Fraction(2)]], [Fraction(1)])
        with self.assertRaises(ValueError):
            coherence_frame_bound([[Fraction(1)]], [])


class CapacityTests(unittest.TestCase):
    def test_cap_values_and_simplex(self) -> None:
        self.assertEqual(max_features_under_coherence(4, Fraction(1, 8)), Fraction(7))
        for d in (2, 3, 5, 8):
            self.assertEqual(max_features_under_coherence(d, Fraction(1, d * d)), Fraction(d + 1))

    def test_cap_nonvacuous_deterministic_cases(self) -> None:
        # orthonormal vectors in R^4: mu^2 = 0, cap = d = 4 >= n
        eye = [[Fraction(int(i == j)) for j in range(4)] for i in range(3)]
        _, mx = gram_coherence_stats(eye)
        self.assertEqual(mx, 0)
        self.assertLessEqual(Fraction(3), max_features_under_coherence(4, mx))
        self.assertEqual(max_features_under_coherence(4, mx), 4)
        # regular simplex in R^3 (Gram level): 4 vectors, cap exactly 4
        _, mx = gram_off_diagonal_squares(regular_simplex_gram(3))
        self.assertEqual(max_features_under_coherence(3, mx), 4)

    def test_cap_respects_random_configurations(self) -> None:
        rng = random.Random(11)
        for _ in range(40):
            dim = rng.randint(2, 4)
            n = rng.randint(2, 8)
            vecs = _random_unit_vectors(rng, n, dim)
            _, mx = gram_coherence_stats(vecs)
            if dim * mx < 1:
                self.assertLessEqual(Fraction(n), max_features_under_coherence(dim, mx))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            max_features_under_coherence(4, Fraction(1, 4))
        with self.assertRaises(ValueError):
            max_features_under_coherence(0, Fraction(0))
        with self.assertRaises(ValueError):
            max_features_under_coherence(2, Fraction(-1))


if __name__ == "__main__":
    unittest.main()
