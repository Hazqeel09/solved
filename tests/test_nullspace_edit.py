"""Tests for null-space constrained weight editing, minimum-norm rank-1 edits, and capacity walls."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.nullspace_edit import (
    _solve_exact,
    constrained_min_norm_edit,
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


def _min_norm_via_normal_equations(w, constraints, values):
    """Independent oracle: least-norm solution x = w + A^T (A A^T)^{-1} (b - A w)."""
    gram = [[dot(a, b) for b in constraints] for a in constraints]
    rhs = [v - dot(a, w) for a, v in zip(constraints, values, strict=True)]
    lam = _solve_exact(gram, rhs)
    return [
        wi + sum(c * a[i] for c, a in zip(lam, constraints, strict=True)) for i, wi in enumerate(w)
    ]


class ConstrainedEditTests(unittest.TestCase):
    def test_matches_normal_equation_oracle_random(self) -> None:
        rng = random.Random(2024)
        done = 0
        while done < 30:
            n = rng.randint(3, 6)
            m = rng.randint(0, n - 2)

            def vec() -> list[Fraction]:
                return [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n)]

            w, k, v = vec(), vec(), Fraction(rng.randint(-9, 9), 2)
            ps = [vec() for _ in range(m)]
            try:
                w_star, cost = constrained_min_norm_edit(w, k, ps, v)
                oracle = _min_norm_via_normal_equations(w, ps + [k], [dot(w, p) for p in ps] + [v])
            except ValueError:
                continue  # dependent constraints: outside the hypotheses
            done += 1
            self.assertEqual(w_star, oracle)
            d = [a - b for a, b in zip(w_star, w, strict=True)]
            self.assertEqual(cost, dot(d, d))
            for p in ps:
                self.assertEqual(dot(w_star, p), dot(w, p))
            self.assertEqual(dot(w_star, k), v)

    def test_minimality_against_feasible_competitors(self) -> None:
        w = [Fraction(1), Fraction(2), Fraction(0), Fraction(-1)]
        k = [Fraction(1), Fraction(1), Fraction(1), Fraction(0)]
        p = [[Fraction(1), Fraction(0), Fraction(0), Fraction(0)]]
        w_star, cost = constrained_min_norm_edit(w, k, p, Fraction(7))
        for z0 in ([0, 1, -1, 0], [0, 0, 0, 1]):  # kernel of {p, k}
            z = [Fraction(x) for x in z0]
            self.assertEqual(dot(z, p[0]), 0)
            self.assertEqual(dot(z, k), 0)
            for t in (Fraction(-2), Fraction(1, 3), Fraction(5)):
                w2 = [a + t * b for a, b in zip(w_star, z, strict=True)]
                d = [a - b for a, b in zip(w2, w, strict=True)]
                self.assertEqual(dot(d, d), cost + t * t * dot(z, z))

    def test_cost_inflation_ratio(self) -> None:
        w = [Fraction(0)] * 3
        k = [Fraction(3), Fraction(4), Fraction(0)]
        p = [[Fraction(1), Fraction(0), Fraction(0)]]
        v = Fraction(8)
        _, cost = constrained_min_norm_edit(w, k, p, v)
        unconstrained = min_norm_rank1_edit(w, k, v)
        self.assertEqual(cost / dot(unconstrained, unconstrained), Fraction(25, 16))

    def test_capacity_wall_and_degenerate(self) -> None:
        w = [Fraction(1), Fraction(2)]
        p = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        k = [Fraction(2), Fraction(3)]  # k in span(p)
        with self.assertRaises(ValueError):
            constrained_min_norm_edit(w, k, p, Fraction(0))
        same, cost = constrained_min_norm_edit(w, k, p, dot(w, k))
        self.assertEqual((same, cost), (w, Fraction(0)))
        with self.assertRaises(ValueError):  # dependent preserved keys -> singular Gram
            constrained_min_norm_edit(w, k, [p[0], p[0]], Fraction(1))
        with self.assertRaises(ValueError):
            constrained_min_norm_edit(w, [Fraction(1)], p, Fraction(1))

    def test_sequential_drift_zero_iff(self) -> None:
        u2 = [Fraction(1), Fraction(1)]
        k1 = [Fraction(1), Fraction(-1)]
        self.assertEqual(sequential_edit_interference(u2, u2, k1, Fraction(2), Fraction(5))[0], 0)
        self.assertNotEqual(
            sequential_edit_interference(u2, u2, u2, Fraction(2), Fraction(5))[0], 0
        )
        self.assertEqual(sequential_edit_interference(u2, u2, u2, Fraction(2), Fraction(0))[0], 0)


if __name__ == "__main__":
    unittest.main()
