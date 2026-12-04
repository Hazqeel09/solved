"""Unit tests for solved.tape_pebble."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.tape_pebble import (
    copy_discard_occupancy,
    cut_memory_lower_bound,
    griewank_cost,
    strahler_complete_binary,
)


class TapePebbleTests(unittest.TestCase):
    def test_strahler_cut_griewank_and_slots(self) -> None:
        for h in range(7):
            self.assertEqual(strahler_complete_binary(h), h + 1)

        lb, total = cut_memory_lower_bound([Fraction(8), Fraction(12), Fraction(16)])
        self.assertEqual(lb, Fraction(24))
        self.assertEqual(total, Fraction(36))
        self.assertLessEqual(lb, total)

        t_steps = 64.0
        c_opt, floor = griewank_cost(t_steps, math.sqrt(t_steps))
        self.assertAlmostEqual(c_opt, floor, places=14)
        for m_try in (2.0, 4.0, 16.0, 32.0):
            c_try, _ = griewank_cost(t_steps, m_try)
            self.assertGreater(c_try, floor)

        self.assertEqual(copy_discard_occupancy(5, 3, 2, 5), 5)
        self.assertEqual(copy_discard_occupancy(5, 3, 0, 2), 6)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            strahler_complete_binary(-1)
        with self.assertRaises(ValueError):
            cut_memory_lower_bound([])
        with self.assertRaises(ValueError):
            griewank_cost(0.0, 4.0)
        with self.assertRaises(ValueError):
            copy_discard_occupancy(-1, 0, 0, 0)


if __name__ == "__main__":
    unittest.main()
