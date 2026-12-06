"""Tests for finite flow-matching identities with independent oracles.

Oracles: brute-force enumeration of all permutations (1D matching), direct evaluation on a
rational grid of candidate fields (loss minimizer), and seeded random exact instances.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.flow_matching import (
    conditional_loss,
    conditional_mean_decomposition,
    crossing_penalty_1d,
    discrete_kinetic_action,
    jensen_gap,
    matching_cost_1d,
    mean_velocity_error_1d,
    optimal_matching_cost_1d,
    sorted_matching_cost_1d,
)


def _rv(rng: random.Random, dim: int) -> list[Fraction]:
    return [Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(dim)]


def _random_weights(rng: random.Random, n: int) -> list[Fraction]:
    raw = [rng.randint(0, 5) for _ in range(n)]
    if sum(raw) == 0:
        raw[0] = 1
    total = sum(raw)
    return [Fraction(r, total) for r in raw]


class KineticActionTests(unittest.TestCase):
    def test_identity_and_floor_random(self) -> None:
        rng = random.Random(1)
        for _ in range(50):
            dim, n = rng.randint(1, 3), rng.randint(1, 6)
            incs = [_rv(rng, dim) for _ in range(n)]
            action, dsq, excess = discrete_kinetic_action(incs)
            self.assertEqual(action, dsq + excess)
            self.assertGreaterEqual(action, dsq)
            self.assertGreaterEqual(excess, 0)

    def test_equality_iff_constant(self) -> None:
        action, dsq, excess = discrete_kinetic_action([[Fraction(2), Fraction(2)]] * 3)
        self.assertEqual(excess, 0)
        self.assertEqual(action, dsq)
        _, _, excess2 = discrete_kinetic_action([[Fraction(1)], [Fraction(3)]])
        self.assertGreater(excess2, 0)
        # single step: always equality
        self.assertEqual(discrete_kinetic_action([[Fraction(5), Fraction(-1)]])[2], 0)

    def test_same_endpoints_straight_is_cheapest_by_enumeration(self) -> None:
        # fixed displacement D = 6 in 3 steps over small integer increments: brute force
        best = None
        for a in range(-6, 13):
            for b in range(-6, 13):
                c = 6 - a - b
                act = discrete_kinetic_action([[Fraction(a)], [Fraction(b)], [Fraction(c)]])[0]
                best = act if best is None else min(best, act)
        self.assertEqual(best, 36)  # = ||D||^2 attained at a=b=c=2
        self.assertEqual(best, discrete_kinetic_action([[Fraction(2)]] * 3)[1])

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            discrete_kinetic_action([])
        with self.assertRaises(ValueError):
            discrete_kinetic_action([[Fraction(1)], [Fraction(1), Fraction(2)]])


class ConditionalMeanTests(unittest.TestCase):
    def test_decomposition_random(self) -> None:
        rng = random.Random(2)
        for _ in range(50):
            dim, n = rng.randint(1, 3), rng.randint(1, 6)
            vs = [_rv(rng, dim) for _ in range(n)]
            w = _random_weights(rng, n)
            total, mean_sq, var = conditional_mean_decomposition(w, vs)
            self.assertEqual(total, mean_sq + var)
            self.assertLessEqual(mean_sq, total)

    def test_equality_on_support_and_zero_weight(self) -> None:
        w = [Fraction(1, 2), Fraction(1, 2), Fraction(0)]
        vs = [[Fraction(1)], [Fraction(1)], [Fraction(100)]]
        total, mean_sq, var = conditional_mean_decomposition(w, vs)
        self.assertEqual(var, 0)
        self.assertEqual(total, mean_sq)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            conditional_mean_decomposition([Fraction(1, 2)], [[Fraction(1)]])
        with self.assertRaises(ValueError):
            conditional_mean_decomposition(
                [Fraction(-1), Fraction(2)], [[Fraction(1)], [Fraction(1)]]
            )


class MatchingTests(unittest.TestCase):
    def test_sorted_matching_is_brute_force_optimal(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            n = rng.randint(1, 6)
            xs = [Fraction(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(n)]
            ys = [Fraction(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(n)]
            self.assertEqual(sorted_matching_cost_1d(xs, ys), optimal_matching_cost_1d(xs, ys))

    def test_crossing_penalty_matches_enumeration(self) -> None:
        x0, x1, y0, y1 = Fraction(1), Fraction(4), Fraction(2), Fraction(7)
        mono = matching_cost_1d([x0, x1], [y0, y1], [0, 1])
        cross = matching_cost_1d([x0, x1], [y0, y1], [1, 0])
        self.assertEqual(cross - mono, crossing_penalty_1d(x0, x1, y0, y1))
        self.assertEqual(cross - mono, 30)

    def test_ties_and_validation(self) -> None:
        # equal points: every pairing has the same cost, penalty rule rejects
        with self.assertRaises(ValueError):
            crossing_penalty_1d(Fraction(2), Fraction(2), Fraction(1), Fraction(3))
        xs = [Fraction(1), Fraction(1)]
        self.assertEqual(
            sorted_matching_cost_1d(xs, [Fraction(0), Fraction(5)]),
            optimal_matching_cost_1d(xs, [Fraction(0), Fraction(5)]),
        )
        with self.assertRaises(ValueError):
            matching_cost_1d([Fraction(0)], [Fraction(0)], [1])
        with self.assertRaises(ValueError):
            optimal_matching_cost_1d([], [])


class ConditionalLossTests(unittest.TestCase):
    def test_decomposition_and_unique_minimizer_on_grid(self) -> None:
        w = [Fraction(1, 3), Fraction(2, 3)]
        v = [[Fraction(1), Fraction(0)], [Fraction(4), Fraction(3)]]
        vbar = [Fraction(3), Fraction(2)]
        cfm_opt, fm_opt, off = conditional_loss(w, v, vbar)
        self.assertEqual(fm_opt, 0)
        self.assertEqual(cfm_opt, off)
        for a in range(-4, 11):
            for b in range(-4, 9):
                u = [Fraction(a, 2), Fraction(b, 2)]
                cfm, fm, off_u = conditional_loss(w, v, u)
                self.assertEqual(cfm, fm + off_u)
                self.assertEqual(off_u, off)
                self.assertGreaterEqual(cfm, cfm_opt)
                if cfm == cfm_opt:
                    self.assertEqual(u, vbar)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            conditional_loss([Fraction(1, 2)], [[Fraction(1)]], [Fraction(0)])
        with self.assertRaises(ValueError):
            conditional_loss([Fraction(1)], [[Fraction(1)]], [Fraction(0), Fraction(0)])


class JensenAndEulerTests(unittest.TestCase):
    def test_jensen_gap_convex_costs_random(self) -> None:
        rng = random.Random(21)
        costs = [lambda x: x * x, abs, lambda x: max(x, Fraction(0)), lambda x: x**4]
        for _ in range(40):
            n = rng.randint(1, 6)
            vals = [Fraction(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(n)]
            w = _random_weights(rng, n)
            for c in costs:
                self.assertGreaterEqual(jensen_gap(w, vals, c), 0)

    def test_jensen_equality_and_strict_cases_and_nonconvex(self) -> None:
        w = [Fraction(1, 2), Fraction(1, 2)]
        self.assertEqual(jensen_gap(w, [Fraction(3), Fraction(3)], lambda x: x * x), 0)
        self.assertEqual(jensen_gap(w, [Fraction(1), Fraction(3)], lambda x: x * x), 1)
        # a concave cost violates the inequality, so convexity is needed
        self.assertLess(jensen_gap(w, [Fraction(0), Fraction(4)], lambda x: -x * x), 0)
        with self.assertRaises(ValueError):
            jensen_gap([Fraction(1, 2)], [Fraction(1)], abs)
        with self.assertRaises(ValueError):
            jensen_gap([], [], abs)

    def test_mean_velocity_error_bound(self) -> None:
        rng = random.Random(22)
        for _ in range(50):
            n = rng.randint(1, 7)
            vs = [Fraction(rng.randint(-9, 9), rng.randint(1, 3)) for _ in range(n)]
            v0 = Fraction(rng.randint(-5, 5))
            lhs, rhs = mean_velocity_error_1d(vs, v0)
            self.assertLessEqual(lhs, rhs)
        # constant velocities: error 0; opposite deviations: strict gap
        self.assertEqual(mean_velocity_error_1d([Fraction(2)] * 4, Fraction(2)), (0, 0))
        self.assertEqual(mean_velocity_error_1d([Fraction(1), Fraction(3)], Fraction(2)), (0, 1))
        with self.assertRaises(ValueError):
            mean_velocity_error_1d([], Fraction(0))


if __name__ == "__main__":
    unittest.main()
