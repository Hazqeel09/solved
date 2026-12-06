"""Tests for solved.lll_lattice: exact LLL against a brute-force shortest-vector oracle."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.lll_lattice import (
    gauss_hermite_gap,
    gauss_hermite_holds,
    gram_det,
    gram_schmidt,
    hadamard_gap,
    hadamard_holds,
    is_lll_reduced,
    lll_first_vector_factor,
    lll_reduce,
    lovasz_swap_ratio,
    same_lattice,
    shortest_vector_sq,
)


def rand_basis(rng: random.Random, n: int, mag: int) -> list[list[int]]:
    while True:
        b = [[rng.randint(-mag, mag) for _ in range(n)] for _ in range(n)]
        try:
            gram_schmidt(b)
            return b
        except ValueError:
            continue


def norm2(v) -> int:
    return sum(x * x for x in v)


class LLLTests(unittest.TestCase):
    def test_reduce_output_properties_randomized(self) -> None:
        rng = random.Random(1982)
        for n in (2, 3, 4):
            for _ in range(8):
                b = rand_basis(rng, n, 9)
                for delta in (F(3, 4), F(99, 100), F(1, 2)):
                    r = lll_reduce(b, delta)
                    self.assertTrue(is_lll_reduced(r, delta))
                    self.assertTrue(same_lattice(b, r))
                    self.assertEqual(gram_det(b), gram_det(r))

    def test_first_vector_bound_vs_bruteforce(self) -> None:
        rng = random.Random(5)
        for n in (2, 3):
            for _ in range(15):
                b = rand_basis(rng, n, 12)
                for delta in (F(3, 4), F(1)):
                    r = lll_reduce(b, delta)
                    lam1 = shortest_vector_sq(r)
                    self.assertEqual(lam1, shortest_vector_sq(b))  # same lattice
                    self.assertLessEqual(norm2(r[0]), lll_first_vector_factor(delta, n) * lam1)
                    self.assertGreaterEqual(norm2(r[0]), lam1)

    def test_known_small_lattices(self) -> None:
        self.assertEqual(shortest_vector_sq([[1, 0], [0, 1]]), 1)
        self.assertEqual(shortest_vector_sq([[1, 1], [1, 2]]), 1)  # lattice is Z^2
        self.assertEqual(shortest_vector_sq([[3, 0], [0, 5]]), 9)
        self.assertEqual(lll_reduce([[1, 0], [0, 1]]), [[1, 0], [0, 1]])
        r = lll_reduce([[1, 1], [1, 2]])
        self.assertEqual(sorted(norm2(v) for v in r), [1, 1])

    def test_not_reduced_is_detected(self) -> None:
        self.assertFalse(is_lll_reduced([[1, 0], [5, 1]]))  # mu = 5
        self.assertFalse(is_lll_reduced([[10, 0], [0, 1]]))  # Lovasz fails
        self.assertTrue(is_lll_reduced([[10, 0], [0, 1]], F(1, 100) + F(1, 4)) is False)

    def test_factor_values(self) -> None:
        self.assertEqual(lll_first_vector_factor(F(3, 4), 5), 16)
        self.assertEqual(lll_first_vector_factor(F(3, 4), 1), 1)
        self.assertEqual(lll_first_vector_factor(F(1), 3), F(16, 9))

    def test_hadamard_exact(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            n = rng.randint(1, 4)
            b = rand_basis(rng, n, 7)
            self.assertTrue(hadamard_holds(b))
        self.assertTrue(hadamard_holds([[2, 0], [0, 3]]))
        self.assertEqual(hadamard_gap([[2, 0], [0, 3]]), 0)  # equality for orthogonal rows
        self.assertEqual(hadamard_gap([[1, 1], [1, 2]]), 2 * 5 - 1)  # strict: 10 - 1
        with self.assertRaises(ValueError):
            hadamard_gap([[1, 2, 3], [4, 5, 6]])

    def test_gauss_hermite_and_attainment(self) -> None:
        # hexagonal Gram matrix [[2,1],[1,2]]: equality 3*4 == 4*3
        self.assertTrue(gauss_hermite_holds(2, 1, 2))
        self.assertEqual(gauss_hermite_gap(2, 1, 2), 0)
        # square lattice: strict
        self.assertTrue(gauss_hermite_holds(1, 0, 1))
        self.assertEqual(gauss_hermite_gap(1, 0, 1), 1)
        # exhaustively: every Gauss-reduced Gram matrix with entries <= 12 satisfies it
        for g11 in range(1, 13):
            for g22 in range(g11, 13):
                for g12 in range(-(g11 // 2), g11 // 2 + 1):
                    self.assertTrue(gauss_hermite_holds(g11, g12, g22))
        with self.assertRaises(ValueError):
            gauss_hermite_holds(2, 2, 2)

    def test_swap_ratio(self) -> None:
        self.assertEqual(lovasz_swap_ratio(F(4), F(2)), F(1, 2))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            lll_reduce([[1, 0], [0, 1]], F(1, 4))
        with self.assertRaises(ValueError):
            lll_reduce([[1, 0], [0, 1]], F(11, 10))
        with self.assertRaises(ValueError):
            lll_reduce([[1, 2], [2, 4]])
        with self.assertRaises(ValueError):
            lll_reduce([])
        with self.assertRaises(ValueError):
            lll_first_vector_factor(F(3, 4), 0)
        with self.assertRaises(ValueError):
            lovasz_swap_ratio(F(0), F(1))
        with self.assertRaises(ValueError):
            gram_schmidt([[1, 0], [0, 1], [1, 1]])


if __name__ == "__main__":
    unittest.main()
