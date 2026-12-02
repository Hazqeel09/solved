"""Tests for null-space constrained weight editing, minimum-norm rank-1 edits, and capacity walls."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.nullspace_edit import (
    dot,
    min_norm_rank1_edit,
    null_projected_rank1_edit,
    sequential_edit_interference,
)


class NullspaceEditTests(unittest.TestCase):
    def test_min_norm_rank1_edit_pythagorean_optimality(self) -> None:
        w = [Fraction(1), Fraction(2), Fraction(-1)]
        k = [Fraction(1), Fraction(0), Fraction(2)]
        v = Fraction(9)
        w_star = min_norm_rank1_edit(w, k, v)
        self.assertEqual(dot(w_star, k), v)
        # Construct another feasible w' differing by a vector orthogonal to k: (-2, 3, 1)
        w_alt = [w_star[0] - 2, w_star[1] + 3, w_star[2] + 1]
        self.assertEqual(dot(w_alt, k), v)
        d_alt = [a - b for a, b in zip(w_alt, w, strict=True)]
        d_star = [a - b for a, b in zip(w_star, w, strict=True)]
        d_diff = [a - b for a, b in zip(w_alt, w_star, strict=True)]
        self.assertEqual(dot(d_alt, d_alt), dot(d_star, d_star) + dot(d_diff, d_diff))

    def test_null_projected_rank1_edit_zero_drift_and_cost(self) -> None:
        w = [Fraction(1), Fraction(1), Fraction(1)]
        p = [Fraction(1), Fraction(0), Fraction(0)]  # preserved key
        k = [Fraction(3), Fraction(4), Fraction(0)]
        k_perp = [Fraction(0), Fraction(4), Fraction(0)]  # orthogonal to p and k_par=(3,0,0)
        w_star, sq_norm = null_projected_rank1_edit(w, k, k_perp, Fraction(15))
        self.assertEqual(dot(w_star, p), dot(w, p))  # exact zero drift on preserved key!
        self.assertEqual(dot(w_star, k), Fraction(15))
        # Exact cost inflation factor ||k||^2 / ||k_perp||^2 = 25 / 16
        unconstrained = min_norm_rank1_edit(w, k, Fraction(15))
        d_un = [a - b for a, b in zip(unconstrained, w, strict=True)]
        self.assertEqual(sq_norm / dot(d_un, d_un), Fraction(25, 16))

    def test_sequential_edit_interference_and_validation(self) -> None:
        u1 = [Fraction(1), Fraction(0)]
        u2 = [Fraction(0), Fraction(1)]
        drift, sq = sequential_edit_interference(u1, u2, u1, Fraction(3), Fraction(4))
        self.assertEqual(drift, Fraction(0))
        self.assertEqual(sq, Fraction(25))

        with self.assertRaises(ValueError):
            min_norm_rank1_edit([Fraction(1)], [Fraction(0)], Fraction(1))
        with self.assertRaises(ValueError):
            null_projected_rank1_edit(
                [Fraction(1), Fraction(1)],
                [Fraction(2), Fraction(1)],
                [Fraction(1), Fraction(0)],
                Fraction(2),
            )


if __name__ == "__main__":
    unittest.main()
