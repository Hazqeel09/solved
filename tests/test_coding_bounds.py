"""Unit tests for solved.coding_bounds."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.coding_bounds import (
    hamming_ball_volume,
    plotkin_binary_ceiling,
    singleton_ceiling,
    sphere_packing_and_gv_bounds,
)


class CodingBoundsTests(unittest.TestCase):
    def test_singleton_plotkin_hamming_and_gv(self) -> None:
        self.assertEqual(singleton_ceiling(2, 7, 3), 32)
        self.assertEqual(plotkin_binary_ceiling(7, 4), Fraction(8, 1))
        self.assertEqual(hamming_ball_volume(2, 7, 1), 8)

        gv_lb, ham_ub = sphere_packing_and_gv_bounds(2, 7, 3)
        # Hamming [7, 4, 3] code has |C| = 16, hitting exact sphere-packing ceiling 128/8 = 16
        self.assertEqual(ham_ub, Fraction(16, 1))
        self.assertLessEqual(gv_lb, ham_ub)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            singleton_ceiling(1, 5, 2)
        with self.assertRaises(ValueError):
            plotkin_binary_ceiling(6, 3)
        with self.assertRaises(ValueError):
            hamming_ball_volume(2, 4, 5)
        with self.assertRaises(ValueError):
            sphere_packing_and_gv_bounds(2, 5, 0)


if __name__ == "__main__":
    unittest.main()
