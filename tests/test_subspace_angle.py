"""Unit tests for solved.subspace_angle."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.subspace_angle import (
    gram_schmidt_residual,
    rank1_projector_frob_sq,
    two_donor_min_norm_sq,
)


class SubspaceAngleTests(unittest.TestCase):
    def test_projector_frob_two_donor_and_gs(self) -> None:
        u = [Fraction(3, 5), Fraction(4, 5)]
        v = [Fraction(4, 5), Fraction(3, 5)]
        direct_frob = sum((u[i] * u[j] - v[i] * v[j]) ** 2 for i in range(2) for j in range(2))
        self.assertEqual(rank1_projector_frob_sq(u, v), direct_frob)

        c = Fraction(9, 10)
        self.assertEqual(
            two_donor_min_norm_sq(Fraction(1), Fraction(-1), c),
            Fraction(2, 1) / (Fraction(1, 1) - c),
        )
        self.assertGreater(two_donor_min_norm_sq(Fraction(1), Fraction(-1), c), Fraction(2, 1))

        perp, perp_sq = gram_schmidt_residual(u, [Fraction(1), Fraction(0)])
        self.assertEqual(sum(x * y for x, y in zip(u, perp)), Fraction(0))
        self.assertEqual(Fraction(3, 5) ** 2 + perp_sq, Fraction(1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            rank1_projector_frob_sq([Fraction(1), Fraction(1)], [Fraction(1), Fraction(0)])
        with self.assertRaises(ValueError):
            two_donor_min_norm_sq(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            gram_schmidt_residual([Fraction(2)], [Fraction(1)])


if __name__ == "__main__":
    unittest.main()
