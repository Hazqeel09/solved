"""Tests for Heron/Cayley-Menger identities, triangle closure, and rank-one distance to the identity."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from solved.triangle_closure import (
    cayley_menger_det_three_points,
    det3,
    det_gauss,
    gram3,
    heron_16_area_sq,
    min_interface_contacts,
    planar_twice_signed_area,
    rank1_identity_frob_sq,
    squared_dist,
    triangle_tighten_bounds,
)


class TriangleClosureTests(unittest.TestCase):
    def test_heron_cayley_menger_and_gram_tetrahedron(self) -> None:
        # 3-4-5 right triangle: Area = 6 -> 16 * Area^2 = 576
        self.assertEqual(heron_16_area_sq(Fraction(3), Fraction(4), Fraction(5)), Fraction(576))
        # Degenerate collinear triangle 2-3-5 -> 0
        self.assertEqual(heron_16_area_sq(Fraction(2), Fraction(3), Fraction(5)), Fraction(0))
        # Violated triangle inequality 1-2-5 -> strictly negative
        self.assertLess(heron_16_area_sq(Fraction(1), Fraction(2), Fraction(5)), Fraction(0))

        m = [
            [Fraction(2), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(3), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(2)],
        ]
        self.assertEqual(det3(gram3(m)), det3(m) ** 2)
        # Coplanar singular edge matrix
        m_flat = [
            [Fraction(1), Fraction(2), Fraction(3)],
            [Fraction(4), Fraction(5), Fraction(6)],
            [Fraction(7), Fraction(8), Fraction(9)],
        ]
        self.assertEqual(det3(m_flat), Fraction(0))
        self.assertEqual(det3(gram3(m_flat)), Fraction(0))

    def test_triangle_tightening_and_rank1_frobenius_floor(self) -> None:
        # True metric triangle (5, 3, 4) inside loose box bounds
        new_l, new_u = triangle_tighten_bounds(
            Fraction(1), Fraction(10), Fraction(3), Fraction(4), Fraction(4), Fraction(4)
        )
        self.assertEqual(new_l, Fraction(1))
        self.assertEqual(new_u, Fraction(8))
        self.assertLessEqual(new_l, Fraction(5))
        self.assertLessEqual(Fraction(5), new_u)
        self.assertLess(new_u - new_l, Fraction(9))

        for a, b in (
            ([Fraction(1), Fraction(0)], [Fraction(1), Fraction(0)]),
            ([Fraction(1, 2), Fraction(1, 2)], [Fraction(1), Fraction(1)]),
            ([Fraction(3), Fraction(-2)], [Fraction(1, 4), Fraction(5)]),
        ):
            frob_sq, excess = rank1_identity_frob_sq(a, b)
            self.assertEqual(frob_sq, Fraction(1) + excess)
            self.assertGreaterEqual(frob_sq, Fraction(1))
        # Attainment at e_1 e_1^T
        frob_opt, excess_opt = rank1_identity_frob_sq(
            [Fraction(1), Fraction(0)], [Fraction(1), Fraction(0)]
        )
        self.assertEqual(frob_opt, Fraction(1))
        self.assertEqual(excess_opt, Fraction(0))

    def test_interface_contacts_and_validation(self) -> None:
        self.assertEqual(min_interface_contacts(Fraction(15), Fraction(2)), Fraction(15, 2))
        with self.assertRaises(ValueError):
            heron_16_area_sq(Fraction(-1), Fraction(2), Fraction(2))
        with self.assertRaises(ValueError):
            det3([[Fraction(1)]])
        with self.assertRaises(ValueError):
            triangle_tighten_bounds(
                Fraction(5), Fraction(3), Fraction(1), Fraction(2), Fraction(1), Fraction(2)
            )
        with self.assertRaises(ValueError):
            rank1_identity_frob_sq([Fraction(1)], [Fraction(1)])
        with self.assertRaises(ValueError):
            min_interface_contacts(Fraction(1), Fraction(0))

    def test_planar_points_heron_and_cayley_menger_oracle(self) -> None:
        # Independent oracles: coordinates -> squared distances -> (i) 4*cross^2 (ii) elimination det.
        rng = random.Random(3)
        for _ in range(60):
            pts = [(Fraction(rng.randint(-6, 6)), Fraction(rng.randint(-6, 6))) for _ in range(3)]
            p, q, r = pts
            a2, b2, c2 = squared_dist(q, r), squared_dist(p, r), squared_dist(p, q)
            cross = planar_twice_signed_area(p, q, r)
            heron = 2 * (a2 * b2 + a2 * c2 + b2 * c2) - (a2 * a2 + b2 * b2 + c2 * c2)
            self.assertEqual(heron, 4 * cross * cross)
            self.assertGreaterEqual(heron, 0)
            self.assertEqual(cayley_menger_det_three_points(a2, b2, c2), -heron)
        # collinear (edges 2, 3, 5): zero area; 3-4-5 right triangle: 16 Area^2 = 576
        self.assertEqual(cayley_menger_det_three_points(Fraction(4), Fraction(9), Fraction(25)), 0)
        self.assertEqual(
            cayley_menger_det_three_points(Fraction(9), Fraction(16), Fraction(25)), -576
        )

    def test_triangle_tightening_soundness_random(self) -> None:
        rng = random.Random(5)
        for _ in range(300):
            pts = [(Fraction(rng.randint(-5, 5)), Fraction(rng.randint(-5, 5))) for _ in range(3)]
            # true distances in the L1 metric (a genuine metric, exact rationals)
            d = {
                (i, j): abs(pts[i][0] - pts[j][0]) + abs(pts[i][1] - pts[j][1])
                for i, j in ((0, 1), (0, 2), (1, 2))
            }
            box = {k: (v - rng.randint(0, 3), v + rng.randint(0, 3)) for k, v in d.items()}
            lo, hi = triangle_tighten_bounds(
                box[(0, 1)][0],
                box[(0, 1)][1],
                box[(0, 2)][0],
                box[(0, 2)][1],
                box[(1, 2)][0],
                box[(1, 2)][1],
            )
            self.assertLessEqual(lo, d[(0, 1)])
            self.assertLessEqual(d[(0, 1)], hi)
            self.assertLessEqual(hi - lo, box[(0, 1)][1] - box[(0, 1)][0])

    def test_rank_one_floor_equality_and_grid_minimum(self) -> None:
        # Brute force on a rational grid: min ||I - a b^T||_F^2 = 1, equality iff the stated condition.
        grid = [Fraction(k, 2) for k in range(-4, 5)]
        minimum, equal_cases = None, 0
        for a0, a1, b0, b1 in itertools.product(grid, repeat=4):
            q, _ = rank1_identity_frob_sq([a0, a1], [b0, b1])
            minimum = q if minimum is None else min(minimum, q)
            cond = a0 * b0 + a1 * b1 == 1 and a0 * b1 == a1 * b0
            self.assertEqual(q == 1, cond)
            equal_cases += q == 1
        self.assertEqual(minimum, 1)
        self.assertGreater(equal_cases, 0)

    def test_det_gauss_edge_cases(self) -> None:
        self.assertEqual(det_gauss([[Fraction(2)]]), 2)
        self.assertEqual(det_gauss([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]), -1)
        with self.assertRaises(ValueError):
            det_gauss([[Fraction(1), Fraction(2)]])


if __name__ == "__main__":
    unittest.main()
