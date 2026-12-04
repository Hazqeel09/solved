"""Unit tests for solved.crn_variance."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.crn_variance import (
    antithetic_mean_variance,
    crn_difference_variance,
    seat_swapped_diff,
    stratified_variance_decomp,
)


class CRNVarianceTests(unittest.TestCase):
    def test_crn_antithetic_seat_swap_and_stratified(self) -> None:
        v_ind, v_crn = crn_difference_variance(Fraction(2), Fraction(2), Fraction(3, 4))
        self.assertLess(v_crn, v_ind)
        self.assertEqual(v_ind / v_crn, Fraction(4, 1))

        self.assertEqual(antithetic_mean_variance(Fraction(3), Fraction(-1)), Fraction(0))
        self.assertLess(
            antithetic_mean_variance(Fraction(2), Fraction(-1, 2)),
            antithetic_mean_variance(Fraction(2), Fraction(0)),
        )

        self.assertEqual(seat_swapped_diff(Fraction(7), Fraction(4), Fraction(13, 5)), Fraction(3))

        within, between, total = stratified_variance_decomp(
            [Fraction(1, 2), Fraction(1, 2)],
            [Fraction(2), Fraction(6)],
            [Fraction(1), Fraction(3)],
        )
        self.assertEqual(within, Fraction(2))
        self.assertEqual(between, Fraction(4))
        self.assertEqual(total, Fraction(6))
        self.assertLessEqual(within, total)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            crn_difference_variance(Fraction(1), Fraction(1), Fraction(2))
        with self.assertRaises(ValueError):
            antithetic_mean_variance(Fraction(0), Fraction(0))
        with self.assertRaises(ValueError):
            stratified_variance_decomp([Fraction(1, 2)], [Fraction(1)], [Fraction(1)])


if __name__ == "__main__":
    unittest.main()
