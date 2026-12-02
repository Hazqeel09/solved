"""Tests for MoE load balancing, capacity token drop, routing collapse, and top-k TV shift."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.moe_routing import (
    moe_aux_load_balance_loss,
    moe_collapse_collision_floor,
    moe_token_drop_fraction,
    topk_renormalization_l1_shift,
)


class MoERoutingTests(unittest.TestCase):
    def test_load_balance_and_token_drops(self) -> None:
        l_u, ex_u = moe_aux_load_balance_loss([Fraction(1, 4)] * 4)
        self.assertEqual(l_u, Fraction(1))
        self.assertEqual(ex_u, Fraction(0))

        l_s, ex_s = moe_aux_load_balance_loss(
            [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)]
        )
        self.assertEqual(l_s, Fraction(1) + ex_s)
        self.assertEqual(l_s, Fraction(2))

        drop = moe_token_drop_fraction(
            [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)], Fraction(3, 4)
        )
        # C/E = 1/4 -> dropped = 1/4 + 0 + 0 = 1/4 >= 1 - 3/4 = 1/4
        self.assertEqual(drop, Fraction(1, 4))

    def test_collapse_floor_and_topk_tv(self) -> None:
        floor = moe_collapse_collision_floor(4, Fraction(7, 10))
        actual = (
            Fraction(7, 10) ** 2 + Fraction(2, 10) ** 2 + Fraction(1, 10) ** 2 + Fraction(0) ** 2
        )
        self.assertLessEqual(floor, actual)
        self.assertEqual(
            moe_collapse_collision_floor(4, Fraction(7, 10)),
            Fraction(7, 10) ** 2 + 3 * Fraction(1, 10) ** 2,
        )

        l1 = topk_renormalization_l1_shift(
            [Fraction(1, 2), Fraction(3, 10), Fraction(2, 10)], [0, 1]
        )
        self.assertEqual(l1, Fraction(4, 10))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            moe_aux_load_balance_loss([Fraction(1, 2)])
        with self.assertRaises(ValueError):
            moe_token_drop_fraction([Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            moe_collapse_collision_floor(1, Fraction(1, 2))
        with self.assertRaises(ValueError):
            topk_renormalization_l1_shift([Fraction(1, 2), Fraction(1, 2)], [2])


if __name__ == "__main__":
    unittest.main()
