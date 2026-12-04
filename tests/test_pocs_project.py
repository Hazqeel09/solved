"""Tests for POCS Fejer monotonicity, Friedrichs contraction, and relaxation optimality."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.pocs_project import (
    fejer_projection_margin,
    friedrichs_contraction_factor,
    relaxed_descent_coefficient,
)


class POCSProjectTests(unittest.TestCase):
    def test_fejer_friedrichs_and_relaxation(self) -> None:
        # Project x = (3, 4) onto half-space {z_1 <= 0}: p = (0, 4); feasible y = (-2, 1)
        d_py, d_xp, d_xy = fejer_projection_margin(
            [Fraction(3), Fraction(4)], [Fraction(0), Fraction(4)], [Fraction(-2), Fraction(1)]
        )
        self.assertLessEqual(d_py + d_xp, d_xy)
        self.assertEqual(d_py, Fraction(13))
        self.assertEqual(d_xp, Fraction(9))
        self.assertEqual(d_xy, Fraction(34))

        self.assertEqual(friedrichs_contraction_factor(Fraction(1, 2), 3), Fraction(1, 64))
        self.assertEqual(relaxed_descent_coefficient(Fraction(1)), Fraction(1))
        self.assertLess(relaxed_descent_coefficient(Fraction(3, 2)), Fraction(1))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            fejer_projection_margin([], [], [])
        with self.assertRaises(ValueError):
            friedrichs_contraction_factor(Fraction(1), 2)
        with self.assertRaises(ValueError):
            relaxed_descent_coefficient(Fraction(2))


if __name__ == "__main__":
    unittest.main()
