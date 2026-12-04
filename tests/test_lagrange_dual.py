"""Unit tests for solved.lagrange_dual."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.lagrange_dual import (
    can_prune_branch,
    lagrangian_eval,
    polyak_step_update,
)


class LagrangeDualTests(unittest.TestCase):
    def test_weak_duality_polyak_and_bnb(self) -> None:
        # Feasible g <= 0, lam >= 0 => L(x, lam) <= f(x)
        lag = lagrangian_eval(Fraction(10), [Fraction(-2), Fraction(0)], [Fraction(3), Fraction(5)])
        self.assertEqual(lag, Fraction(4))
        self.assertLessEqual(lag, Fraction(10))

        # Complementary slackness => L(x*, lam) == f(x*)
        lag_cs = lagrangian_eval(
            Fraction(10), [Fraction(-2), Fraction(0)], [Fraction(0), Fraction(5)]
        )
        self.assertEqual(lag_cs, Fraction(10))

        # Polyak step on quadratic f(x) = ||x||^2, x* = (0, 0), f* = 0
        x = [Fraction(3), Fraction(4)]
        grad = [Fraction(6), Fraction(8)]
        x_next, drop = polyak_step_update(x, grad, Fraction(25), Fraction(0))
        old_sq = sum(v * v for v in x)
        new_sq = sum(v * v for v in x_next)
        self.assertLessEqual(new_sq, old_sq - drop)
        self.assertLess(new_sq, old_sq)

        self.assertTrue(can_prune_branch(Fraction(12), Fraction(10)))
        self.assertFalse(can_prune_branch(Fraction(9), Fraction(10)))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            lagrangian_eval(Fraction(1), [Fraction(0)], [Fraction(-1)])
        with self.assertRaises(ValueError):
            polyak_step_update([Fraction(1)], [Fraction(0)], Fraction(2), Fraction(0))
        with self.assertRaises(ValueError):
            polyak_step_update([Fraction(1)], [Fraction(1)], Fraction(0), Fraction(0))


if __name__ == "__main__":
    unittest.main()
