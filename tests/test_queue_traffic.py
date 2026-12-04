"""Unit tests for solved.queue_traffic."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.queue_traffic import (
    kingman_gg1_wait,
    pollaczek_khinchine_wait,
    pooled_vs_separate_wait,
)


class QueueTrafficTests(unittest.TestCase):
    def test_pk_md1_mm1_kingman_and_pooling(self) -> None:
        w_md1 = pollaczek_khinchine_wait(Fraction(4, 5), Fraction(2, 1), Fraction(0, 1))
        w_mm1 = pollaczek_khinchine_wait(Fraction(4, 5), Fraction(2, 1), Fraction(1, 1))
        self.assertEqual(w_md1 * 2, w_mm1)
        self.assertEqual(w_mm1, Fraction(8, 1))

        wk1 = kingman_gg1_wait(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(2))
        wk2 = kingman_gg1_wait(Fraction(1, 2), Fraction(3, 2), Fraction(1, 2), Fraction(2))
        wk3 = kingman_gg1_wait(Fraction(3, 4), Fraction(1, 2), Fraction(1, 2), Fraction(2))
        self.assertLess(wk1, wk2)
        self.assertLess(wk1, wk3)

        w_sep, w_pool = pooled_vs_separate_wait(Fraction(3, 4), Fraction(2), 4)
        self.assertEqual(w_pool * 4, w_sep)
        self.assertLess(w_pool, w_sep)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            pollaczek_khinchine_wait(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            kingman_gg1_wait(Fraction(1, 2), Fraction(-1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            pooled_vs_separate_wait(Fraction(1, 2), Fraction(0), 2)


if __name__ == "__main__":
    unittest.main()
