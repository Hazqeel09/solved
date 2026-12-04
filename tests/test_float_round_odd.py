"""Unit tests for solved.float_round_odd."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.float_round_odd import (
    argmax_margin_preserved,
    cancellation_condition_number,
    round_to_nearest_grid,
    sterbenz_diff_exact,
)


class FloatRoundOddTests(unittest.TestCase):
    def test_sterbenz_nearest_margin_and_cancel(self) -> None:
        diff, idx = sterbenz_diff_exact(13, 10, Fraction(1, 16))
        self.assertEqual(idx, 3)
        self.assertEqual(diff, Fraction(3, 16))
        self.assertLessEqual(abs(idx), 10)

        u = Fraction(1, 8)
        for val in (Fraction(0), Fraction(1, 16), Fraction(7, 13), Fraction(-19, 11)):
            _, err = round_to_nearest_grid(val, u)
            self.assertLessEqual(abs(err), u / 2)

        z = [Fraction(10), Fraction(7), Fraction(5)]
        q = [Fraction(9), Fraction(8), Fraction(6)]
        self.assertTrue(argmax_margin_preserved(z, q, Fraction(1)))

        cond = cancellation_condition_number(Fraction(1001, 1000), Fraction(-1, 1))
        self.assertEqual(cond, Fraction(2001, 1))
        self.assertGreaterEqual(cond, Fraction(1, 1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            sterbenz_diff_exact(30, 10, Fraction(1, 8))
        with self.assertRaises(ValueError):
            round_to_nearest_grid(Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            argmax_margin_preserved(
                [Fraction(1), Fraction(2)], [Fraction(1), Fraction(5)], Fraction(1)
            )
        with self.assertRaises(ValueError):
            cancellation_condition_number(Fraction(3), Fraction(-3))


if __name__ == "__main__":
    unittest.main()
