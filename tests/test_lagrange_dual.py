"""Tests for solved.lagrange_dual against brute-force primal optima on finite problems."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.lagrange_dual import (
    can_prune_branch,
    dual_value,
    lagrangian_eval,
    polyak_step_update,
    primal_optimum,
)

POINTS = [F(k, 2) for k in range(-8, 9)]  # -4 .. 4 step 1/2


def f(x: F) -> F:
    return x * x - x


def g1(x: F) -> F:
    return F(1) - x  # x >= 1


def g2(x: F) -> F:
    return x - 3  # x <= 3


class WeakDualityTests(unittest.TestCase):
    def test_weak_duality_randomized(self) -> None:
        rng = random.Random(42)
        p = primal_optimum(POINTS, f, [g1, g2])
        self.assertEqual(p, F(0))  # x = 1: 1 - 1 = 0 ; smaller x infeasible
        for _ in range(200):
            lam = [F(rng.randint(0, 40), rng.randint(1, 8)) for _ in range(2)]
            d = dual_value(POINTS, f, [g1, g2], lam)
            self.assertLessEqual(d, p)
            for x in POINTS:
                if g1(x) <= 0 and g2(x) <= 0:
                    self.assertLessEqual(d, lagrangian_eval(f(x), [g1(x), g2(x)], lam))
                    self.assertLessEqual(lagrangian_eval(f(x), [g1(x), g2(x)], lam), f(x))

    def test_zero_gap_and_complementary_slackness(self) -> None:
        # lam = (1, 0): L(x) = x^2 - x + 1 - x = x^2 - 2x + 1, minimized at x = 1 with value 0.
        lam = [F(1), F(0)]
        d = dual_value(POINTS, f, [g1, g2], lam)
        self.assertEqual(d, F(0))
        self.assertEqual(d, primal_optimum(POINTS, f, [g1, g2]))
        xs = F(1)
        self.assertTrue(all(m * g(xs) == 0 for m, g in zip(lam, [g1, g2])))
        # lam = 0 is a suboptimal multiplier (not a duality gap): dual value min f = -1/4 < 0
        self.assertEqual(dual_value(POINTS, f, [g1, g2], [F(0), F(0)]), F(-1, 4))

    def test_nonconvex_finite_problem_has_gap(self) -> None:
        # ground set {0, 1}: minimize -x s.t. 2x - 1 <= 0 -> only x = 0 feasible, primal opt 0
        pts = [F(0), F(1)]
        gap_f = lambda x: -x  # noqa: E731
        gap_g = lambda x: 2 * x - 1  # noqa: E731
        p = primal_optimum(pts, gap_f, [gap_g])
        best = max(dual_value(pts, gap_f, [gap_g], [F(k, 10)]) for k in range(0, 100))
        self.assertEqual(p, 0)
        self.assertLess(best, p)  # strong duality fails without convexity (finite set)

    def test_concavity_of_dual_function(self) -> None:
        rng = random.Random(8)
        for _ in range(100):
            l1 = [F(rng.randint(0, 20), 3) for _ in range(2)]
            l2 = [F(rng.randint(0, 20), 3) for _ in range(2)]
            th = F(rng.randint(0, 10), 10)
            mix = [th * a + (1 - th) * b for a, b in zip(l1, l2)]
            lhs = th * dual_value(POINTS, f, [g1, g2], l1) + (1 - th) * dual_value(
                POINTS, f, [g1, g2], l2
            )
            self.assertLessEqual(lhs, dual_value(POINTS, f, [g1, g2], mix))

    def test_infeasible_and_validation(self) -> None:
        self.assertIsNone(primal_optimum([F(0)], f, [g1]))
        with self.assertRaises(ValueError):
            dual_value([], f, [g1], [F(1)])
        with self.assertRaises(ValueError):
            lagrangian_eval(F(0), [F(1)], [F(-1)])
        with self.assertRaises(ValueError):
            lagrangian_eval(F(0), [F(1)], [F(1), F(1)])


class PruneTests(unittest.TestCase):
    def test_prune_matches_exhaustive_search(self) -> None:
        rng = random.Random(3)
        for _ in range(100):
            vals = [F(rng.randint(-5, 5)) for _ in range(6)]
            lb, inc = F(rng.randint(-5, 5)), F(rng.randint(-5, 5))
            if all(lb <= v for v in vals):  # valid lower bound for the branch
                if can_prune_branch(lb, inc):
                    self.assertTrue(all(inc <= v for v in vals))
        self.assertTrue(can_prune_branch(F(2), F(2)))  # equality prunes (no strict improvement)
        self.assertFalse(can_prune_branch(F(1), F(2)))


class PolyakTests(unittest.TestCase):
    def test_contraction_on_convex_function(self) -> None:
        # f(x) = |x1| + 2|x2|, x* = 0, f* = 0; subgradient g = (sign x1, 2 sign x2)
        rng = random.Random(1)
        for _ in range(100):
            x = [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(2)]
            if x[0] == 0 or x[1] == 0:
                continue
            grad = [F(1 if x[0] > 0 else -1), F(2 if x[1] > 0 else -2)]
            fx = abs(x[0]) + 2 * abs(x[1])
            xn, drop = polyak_step_update(x, grad, fx, F(0))
            before = sum(c * c for c in x)
            after = sum(c * c for c in xn)
            self.assertLessEqual(after, before - drop)
            self.assertLess(after, before)

    def test_exact_equality_in_one_dimension(self) -> None:
        # f(x) = |x|: Polyak step lands exactly on x* = 0 (drop equals the full squared distance)
        xn, drop = polyak_step_update([F(3)], [F(1)], F(3), F(0))
        self.assertEqual(xn, [F(0)])
        self.assertEqual(drop, 9)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            polyak_step_update([F(1)], [F(0)], F(1), F(0))
        with self.assertRaises(ValueError):
            polyak_step_update([F(1)], [F(1)], F(0), F(0))
        with self.assertRaises(ValueError):
            polyak_step_update([], [], F(1), F(0))
        with self.assertRaises(ValueError):
            polyak_step_update([F(1)], [F(1), F(2)], F(1), F(0))


if __name__ == "__main__":
    unittest.main()
