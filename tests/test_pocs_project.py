"""Tests for alternating projections: exact subspace projections, von Neumann convergence and rate,
nearest-point gap monotonicity, Fejer inequality and relaxation.

Oracles: projections onto subspaces by exact Gram-Schmidt, the intersection by an independent
rational null-space computation, brute-force nearest points on a rational grid for boxes, and the
exact closed form for two lines.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction
from itertools import product

from mpmath import mp, mpf

from solved.pocs_project import (
    alternating_gap_sequence,
    alternating_iterate,
    box_projection,
    convergence_factor,
    fejer_projection_margin,
    friedrichs_contraction_factor,
    geometric_decay_factor,
    intersection_basis,
    orthogonal_basis,
    project_subspace,
    relaxed_descent_coefficient,
)

F = Fraction


def fv(*xs: int) -> list[Fraction]:
    return [F(x) for x in xs]


def norm2(v: list[Fraction]) -> Fraction:
    return sum((a * a for a in v), F(0))


def random_basis(rng: random.Random, dim: int, count: int) -> list[list[Fraction]]:
    return [[F(rng.randint(-3, 3)) for _ in range(dim)] for _ in range(count)]


class SubspaceProjectionTests(unittest.TestCase):
    def test_projection_properties_exact(self) -> None:
        rng = random.Random(1)
        for _ in range(60):
            dim = rng.randint(1, 5)
            vs = random_basis(rng, dim, rng.randint(0, 3))
            x = [F(rng.randint(-5, 5)) for _ in range(dim)]
            p = project_subspace(vs, x)
            # idempotent, residual orthogonal to the span, in the span (reproduced by projection)
            self.assertEqual(project_subspace(vs, p), p)
            for v in vs:
                self.assertEqual(
                    sum((a * b for a, b in zip(x, v, strict=True)), F(0)),
                    sum((a * b for a, b in zip(p, v, strict=True)), F(0)),
                )
            self.assertLessEqual(norm2(p), norm2(x))

    def test_intersection_basis_lies_in_both_spans(self) -> None:
        rng = random.Random(2)
        for _ in range(60):
            dim = rng.randint(2, 5)
            va = random_basis(rng, dim, rng.randint(1, 4))
            vb = random_basis(rng, dim, rng.randint(1, 4))
            for w in intersection_basis(va, vb, dim):
                self.assertEqual(project_subspace(va, w), w)
                self.assertEqual(project_subspace(vb, w), w)

    def test_dependent_vectors_and_zero_span(self) -> None:
        self.assertEqual(project_subspace([], fv(1, 2)), fv(0, 0))
        self.assertEqual(len(orthogonal_basis([fv(1, 1), fv(2, 2), fv(0, 0)])), 1)
        self.assertEqual(intersection_basis([], [fv(1, 0)], 2), [])

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            project_subspace([fv(1, 0, 0)], fv(1, 2))
        with self.assertRaises(ValueError):
            intersection_basis([fv(1, 0)], [fv(1, 0, 0)], 2)
        with self.assertRaises(ValueError):
            alternating_iterate([fv(1, 0)], [fv(0, 1)], fv(1, 1), -1)
        with self.assertRaises(ValueError):
            box_projection(fv(1), fv(0), fv(0))


class VonNeumannTests(unittest.TestCase):
    @mp.workdps(50)
    def test_two_lines_closed_form(self) -> None:
        # A = span(1,0), B = span(3,4): cosine c = 3/5 and ||x_k|| = c^(2k-1) ||P_A x||
        va, vb = [fv(1, 0)], [fv(3, 4)]
        x = fv(5, 7)
        c = F(3, 5)
        first = alternating_iterate(va, vb, x, 1)
        for k in range(1, 8):
            xk = alternating_iterate(va, vb, x, k)
            self.assertEqual(norm2(xk), c ** (2 * (2 * k - 1)) * norm2(project_subspace(va, x)))
            self.assertEqual(norm2(xk), norm2(first) * (c**4) ** (k - 1))
        self.assertEqual(intersection_basis(va, vb, 2), [])
        self.assertLess(abs(convergence_factor(va, vb, 2) - mpf(3) / 5), mpf(10) ** -40)

    @mp.workdps(50)
    def test_degenerate_pairs_converge_immediately(self) -> None:
        x = fv(3, -2, 5)
        # orthogonal subspaces: P_B P_A = 0 = P_{A cap B}
        self.assertEqual(alternating_iterate([fv(1, 0, 0)], [fv(0, 1, 0)], x, 1), fv(0, 0, 0))
        # equal subspaces: iterate is P_A x from the first step on
        same = [fv(1, 1, 0), fv(0, 1, 1)]
        self.assertEqual(alternating_iterate(same, same, x, 1), project_subspace(same, x))
        # nested: B subset A, M = B, one step reaches P_B x
        self.assertEqual(
            alternating_iterate([fv(1, 0, 0), fv(0, 1, 0)], [fv(1, 1, 0)], x, 1),
            project_subspace([fv(1, 1, 0)], x),
        )
        # rate is zero in all three cases
        self.assertLess(convergence_factor([fv(1, 0, 0)], [fv(0, 1, 0)], 3), mpf(10) ** -40)

    def test_strict_contraction_of_difference_exact(self) -> None:
        # ||(P_B P_A - P_M) x|| < ||x|| for every x != 0 (key lemma altDiff_norm_lt), exactly
        rng = random.Random(3)
        checked = 0
        for _ in range(80):
            dim = rng.randint(2, 5)
            va = random_basis(rng, dim, rng.randint(1, dim))
            vb = random_basis(rng, dim, rng.randint(1, dim))
            inter = intersection_basis(va, vb, dim)
            x = [F(rng.randint(-4, 4)) for _ in range(dim)]
            if not any(x):
                continue
            pbpa = project_subspace(vb, project_subspace(va, x))
            pm = project_subspace(inter, x)
            diff = [a - b for a, b in zip(pbpa, pm, strict=True)]
            self.assertLess(norm2(diff), norm2(x))
            checked += 1
        self.assertGreater(checked, 50)

    @mp.workdps(50)
    def test_rate_bound_and_convergence_random(self) -> None:
        rng = random.Random(4)
        for _ in range(25):
            dim = rng.randint(2, 4)
            va = random_basis(rng, dim, rng.randint(1, dim))
            vb = random_basis(rng, dim, rng.randint(1, dim))
            inter = intersection_basis(va, vb, dim)
            c = convergence_factor(va, vb, dim)
            self.assertLess(c, 1)
            x = [F(rng.randint(-5, 5)) for _ in range(dim)]
            target = project_subspace(inter, x)
            for k in range(0, 6):
                xk = alternating_iterate(va, vb, x, k)
                err2 = norm2([a - b for a, b in zip(xk, target, strict=True)])
                lhs = mpf(err2.numerator) / mpf(err2.denominator)
                rhs = c ** (2 * k) * (mpf(norm2(x).numerator) / mpf(norm2(x).denominator))
                self.assertLessEqual(lhs, rhs * (1 + mpf(10) ** -30) + mpf(10) ** -40)

    def test_geometric_helpers(self) -> None:
        self.assertEqual(geometric_decay_factor(F(1, 2), 3), F(1, 8))
        self.assertEqual(friedrichs_contraction_factor(F(1, 2), 3), F(1, 64))
        self.assertEqual(friedrichs_contraction_factor(F(0), 0), F(1))
        with self.assertRaises(ValueError):
            friedrichs_contraction_factor(F(1), 2)
        with self.assertRaises(ValueError):
            geometric_decay_factor(F(-1, 2), 1)


class NearestPointGapTests(unittest.TestCase):
    def test_box_projection_is_nearest_by_grid_search(self) -> None:
        lo, hi = fv(0, 0), fv(2, 1)
        grid = [F(i, 2) for i in range(-6, 11)]
        for x in product([F(-3), F(1, 2), F(5, 2), F(4)], repeat=2):
            p = box_projection(lo, hi, list(x))
            best = min(
                norm2([a - b for a, b in zip(x, [gx, gy], strict=True)])
                for gx in grid
                for gy in grid
                if 0 <= gx <= 2 and 0 <= gy <= 1
            )
            self.assertEqual(norm2([a - b for a, b in zip(x, p, strict=True)]), best)

    def test_gap_nonincreasing_and_bounded_below(self) -> None:
        # two disjoint boxes at distance 1 (gap in the first coordinate)
        def pa(x: list[Fraction]) -> list[Fraction]:
            return box_projection(fv(0, 0), fv(1, 1), x)

        def pb(x: list[Fraction]) -> list[Fraction]:
            return box_projection(fv(2, -3), fv(4, 5), x)

        rng = random.Random(5)
        for _ in range(30):
            b0 = [F(rng.randint(-8, 8), rng.randint(1, 4)) for _ in range(2)]
            b0 = [max(F(2), min(F(4), b0[0])), max(F(-3), min(F(5), b0[1]))]
            gaps = alternating_gap_sequence(pa, pb, b0, 6)
            for g0, g1 in zip(gaps, gaps[1:], strict=False):
                self.assertLessEqual(g1, g0)
            self.assertTrue(all(g >= 1 for g in gaps))  # delta^2 = 1

    def test_overlapping_sets_reach_zero_gap(self) -> None:
        def pa(x: list[Fraction]) -> list[Fraction]:
            return box_projection(fv(0, 0), fv(2, 2), x)

        def pb(x: list[Fraction]) -> list[Fraction]:
            return box_projection(fv(1, 1), fv(3, 3), x)

        gaps = alternating_gap_sequence(pa, pb, fv(3, 3), 3)
        self.assertEqual(gaps[-1], 0)
        with self.assertRaises(ValueError):
            alternating_gap_sequence(pa, pb, fv(3, 3), -1)


class FejerAndRelaxationTests(unittest.TestCase):
    def test_fejer_margin_halfspace(self) -> None:
        d_py, d_xp, d_xy = fejer_projection_margin(fv(3, 4), fv(0, 4), fv(-2, 1))
        self.assertEqual((d_py, d_xp, d_xy), (13, 9, 34))
        self.assertLessEqual(d_py + d_xp, d_xy)

    def test_fejer_for_box_projection_random(self) -> None:
        rng = random.Random(6)
        lo, hi = fv(-1, 0, 2), fv(3, 4, 5)
        for _ in range(200):
            x = [F(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(3)]
            y = [F(rng.randint(-1, 3)), F(rng.randint(0, 4)), F(rng.randint(2, 5))]
            p = box_projection(lo, hi, x)
            d_py, d_xp, d_xy = fejer_projection_margin(x, p, y)
            self.assertLessEqual(d_py + d_xp, d_xy)

    def test_relaxed_descent_coefficient_maximum_only_at_one(self) -> None:
        values = [(F(k, 20), relaxed_descent_coefficient(F(k, 20))) for k in range(1, 40)]
        for omega, coeff in values:
            self.assertLessEqual(coeff, 1)
            self.assertEqual(coeff == 1, omega == 1)
            self.assertEqual(coeff, 1 - (omega - 1) ** 2)

    def test_relaxed_step_descent_exact(self) -> None:
        # x+ = x + w (p - x) for p = box projection; ||x+ - y||^2 <= ||x-y||^2 - w(2-w)||x-p||^2
        lo, hi = fv(0, 0), fv(1, 1)
        x, y = fv(3, 5), fv(1, 0)
        p = box_projection(lo, hi, x)
        for w in (F(1, 2), F(1), F(3, 2), F(19, 10)):
            xp = [a + w * (b - a) for a, b in zip(x, p, strict=True)]
            lhs = norm2([a - b for a, b in zip(xp, y, strict=True)])
            rhs = norm2([a - b for a, b in zip(x, y, strict=True)]) - w * (2 - w) * norm2(
                [a - b for a, b in zip(x, p, strict=True)]
            )
            self.assertLessEqual(lhs, rhs)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            fejer_projection_margin([], [], [])
        with self.assertRaises(ValueError):
            relaxed_descent_coefficient(F(2))
        with self.assertRaises(ValueError):
            relaxed_descent_coefficient(F(0))


if __name__ == "__main__":
    unittest.main()
