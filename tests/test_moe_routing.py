"""Tests for MoE load balancing, capacity token drop, routing collapse, and top-k renormalization."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from solved.moe_routing import (
    moe_aux_load_balance_loss,
    moe_collapse_collision_floor,
    moe_token_drop_fraction,
    tokens_dropped_by_assignment,
    topk_renormalization_l1_shift,
    topk_renormalize,
)


def _simplex_grid(e: int, n: int):
    """All probability vectors with denominator n on e coordinates."""
    for cuts in itertools.combinations(range(n + e - 1), e - 1):
        parts = []
        prev = -1
        for c in cuts:
            parts.append(c - prev - 1)
            prev = c
        parts.append(n + e - 2 - prev)
        yield [Fraction(x, n) for x in parts]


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

    def test_aux_loss_range_equality_cases_by_grid_enumeration(self) -> None:
        for e, n in ((2, 6), (3, 6), (4, 4)):
            values = []
            for f in _simplex_grid(e, n):
                loss, excess = moe_aux_load_balance_loss(f)
                self.assertEqual(loss, 1 + excess)
                values.append((loss, f))
            for loss, f in values:
                self.assertTrue(1 <= loss <= e)
                self.assertEqual(loss == 1, all(x == Fraction(1, e) for x in f))
                one_hot = sorted(f) == [Fraction(0)] * (e - 1) + [Fraction(1)]
                self.assertEqual(loss == e, one_hot)  # on this grid: max attained only by one-hot

    def test_capacity_drop_against_token_level_enumeration(self) -> None:
        # Independent oracle: enumerate all E^T token-to-expert assignments.
        for e, t in ((2, 4), (3, 4), (3, 5)):
            for cf in (Fraction(1, 2), Fraction(1), Fraction(5, 4), Fraction(2)):
                min_drop = None
                for assign in itertools.product(range(e), repeat=t):
                    drop = tokens_dropped_by_assignment(assign, e, cf)
                    f = [Fraction(assign.count(i), t) for i in range(e)]
                    self.assertEqual(drop, moe_token_drop_fraction(f, cf))
                    self.assertGreaterEqual(drop, max(Fraction(0), 1 - cf))
                    self.assertGreaterEqual(drop, max(max(Fraction(0), x - cf / e) for x in f))
                    min_drop = drop if min_drop is None else min(min_drop, drop)
                if t % e == 0:
                    # floor max(0, 1 - C) attained at uniform routing
                    self.assertEqual(min_drop, max(Fraction(0), 1 - cf))
                else:
                    self.assertGreaterEqual(min_drop, max(Fraction(0), 1 - cf))

    def test_collapse_floor_attained_and_minimal_by_grid(self) -> None:
        floor = moe_collapse_collision_floor(4, Fraction(7, 10))
        actual = (
            Fraction(7, 10) ** 2 + Fraction(2, 10) ** 2 + Fraction(1, 10) ** 2 + Fraction(0) ** 2
        )
        self.assertLessEqual(floor, actual)
        self.assertEqual(
            moe_collapse_collision_floor(4, Fraction(7, 10)),
            Fraction(7, 10) ** 2 + 3 * Fraction(1, 10) ** 2,
        )
        # grid minimum of the collision sum with a fixed coordinate p_0 = s equals the floor
        # exactly when the remaining mass splits evenly on the grid
        e, n = 4, 12
        for f in _simplex_grid(e, n):
            self.assertGreaterEqual(
                sum((x * x for x in f), Fraction(0)), moe_collapse_collision_floor(e, f[0])
            )
        s = Fraction(6, 12)
        even = [s] + [(1 - s) / 3] * 3
        self.assertEqual(
            sum((x * x for x in even), Fraction(0)), moe_collapse_collision_floor(e, s)
        )
        # non-even split strictly exceeds the floor
        uneven = [s, Fraction(3, 12), Fraction(2, 12), Fraction(1, 12)]
        self.assertGreater(
            sum((x * x for x in uneven), Fraction(0)), moe_collapse_collision_floor(e, s)
        )

    def test_topk_renormalization_l1_shift_by_actual_vector(self) -> None:
        l1 = topk_renormalization_l1_shift(
            [Fraction(1, 2), Fraction(3, 10), Fraction(2, 10)], [0, 1]
        )
        self.assertEqual(l1, Fraction(4, 10))
        rng = random.Random(41)
        for _ in range(100):
            n = rng.randint(1, 6)
            w = [rng.randint(0, 5) for _ in range(n)]
            if sum(w) == 0:
                w[0] = 1
            probs = [Fraction(x, sum(w)) for x in w]
            active = [i for i in range(n) if rng.random() < 0.6 and probs[i] > 0] or [
                max(range(n), key=lambda i: probs[i])
            ]
            tilde = topk_renormalize(probs, active)
            self.assertEqual(sum(tilde, Fraction(0)), 1)
            direct = sum((abs(a - b) for a, b in zip(tilde, probs, strict=True)), Fraction(0))
            self.assertEqual(direct, topk_renormalization_l1_shift(probs, active))
        # keeping everything changes nothing
        self.assertEqual(topk_renormalization_l1_shift([Fraction(1, 2)] * 2, [0, 1]), 0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            moe_aux_load_balance_loss([Fraction(1, 2)])
        with self.assertRaises(ValueError):
            moe_token_drop_fraction([Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            moe_collapse_collision_floor(1, Fraction(1, 2))
        with self.assertRaises(ValueError):
            topk_renormalization_l1_shift([Fraction(1, 2), Fraction(1, 2)], [2])
        with self.assertRaises(ValueError):
            topk_renormalize([Fraction(1, 2), Fraction(1, 2)], [])
        with self.assertRaises(ValueError):
            tokens_dropped_by_assignment([0, 2], 2, Fraction(1))


if __name__ == "__main__":
    unittest.main()
