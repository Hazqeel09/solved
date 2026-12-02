"""Tests for Cayley-Menger realizability, triangle closure, and rank-1 expressivity separation."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.triangle_closure import (
    det3,
    gram3,
    heron_16_area_sq,
    min_interface_contacts,
    rank1_identity_frob_sq,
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

    def test_triangle_tightening_and_rank1_expressivity_floor(self) -> None:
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
        # Sharp attainment at e_1 e_1^T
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


if __name__ == "__main__":
    unittest.main()
