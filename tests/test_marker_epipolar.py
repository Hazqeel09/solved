"""Tests for rigid marker constellation identifiability and epipolar ghost barriers."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.marker_epipolar import (
    altitude_orientation_safe,
    epipolar_ghost_expectation,
    min_edge_gap_identifiable,
    pairwise_edge_lengths,
    third_view_reprojection_residual,
)


class MarkerEpipolarTests(unittest.TestCase):
    def test_constellation_gap_and_altitude_orientation(self) -> None:
        lengths = pairwise_edge_lengths([(0.0, 0.0, 0.0), (3.0, 0.0, 0.0), (0.0, 4.0, 0.0)])
        self.assertEqual(lengths, [3.0, 4.0, 5.0])

        gap, ok = min_edge_gap_identifiable([Fraction(3), Fraction(4), Fraction(5)], Fraction(1, 5))
        self.assertEqual(gap, Fraction(1))
        self.assertTrue(ok)  # 1 > 4 * (1/5) = 4/5
        _, ok_tie = min_edge_gap_identifiable(
            [Fraction(3), Fraction(4), Fraction(5)], Fraction(1, 4)
        )
        self.assertFalse(ok_tie)  # 1 <= 4 * (1/4) -> adversarial swap exists

        self.assertTrue(altitude_orientation_safe(Fraction(10), Fraction(4)))
        self.assertFalse(altitude_orientation_safe(Fraction(10), Fraction(5)))

    def test_epipolar_ghosts_and_third_view_reprojection(self) -> None:
        g1, g_tot = epipolar_ghost_expectation(5, Fraction(800), Fraction(2))
        self.assertEqual(g1, Fraction(4) * Fraction(4, 800))
        self.assertEqual(g_tot, Fraction(5) * g1)

        # Saturation when 2 * delta_y > H
        g1_sat, _ = epipolar_ghost_expectation(4, Fraction(10), Fraction(8))
        self.assertEqual(g1_sat, Fraction(3))

        # Positive and negative depth offsets
        ex_pos, lb_pos = third_view_reprojection_residual(
            Fraction(600), Fraction(1, 5), Fraction(2), Fraction(1, 2)
        )
        self.assertEqual(ex_pos, lb_pos)
        self.assertEqual(ex_pos, Fraction(12))

        ex_neg, lb_neg = third_view_reprojection_residual(
            Fraction(600), Fraction(1, 5), Fraction(2), Fraction(-1, 2)
        )
        self.assertGreater(ex_neg, lb_neg)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            pairwise_edge_lengths([(0.0, 0.0, 0.0), (1.0, 0.0, 0.0)])
        with self.assertRaises(ValueError):
            min_edge_gap_identifiable([Fraction(5), Fraction(3)], Fraction(1))
        with self.assertRaises(ValueError):
            altitude_orientation_safe(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            epipolar_ghost_expectation(0, Fraction(100), Fraction(1))
        with self.assertRaises(ValueError):
            third_view_reprojection_residual(Fraction(100), Fraction(1), Fraction(2), Fraction(-2))


if __name__ == "__main__":
    unittest.main()
