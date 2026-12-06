"""Tests for multi-target Hungarian assignment margins, spectral disambiguation, and occlusion."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.assign_occlusion import (
    assignment_cost,
    blind_cost,
    gaussian_swap_chernoff_margin,
    hungarian,
    hungarian_two_track_costs,
    joint_spectral_mahalanobis,
    max_safe_occlusion_steps,
    occluded_variance,
    safe_horizon,
    should_continue_blind_occlusion,
)


class AssignOcclusionTests(unittest.TestCase):
    def test_hungarian_margin_and_sharp_tie(self) -> None:
        # Separation 5 > 2 * 2 -> strict true-assignment dominance
        c_true, c_swap = hungarian_two_track_costs(
            [Fraction(0), Fraction(0)],
            [Fraction(5), Fraction(0)],
            [Fraction(2), Fraction(0)],
            [Fraction(3), Fraction(0)],
        )
        self.assertLess(c_true, c_swap)

        # Sharp tie at separation 2 * r = 4
        c_true_tie, c_swap_tie = hungarian_two_track_costs(
            [Fraction(0)], [Fraction(4)], [Fraction(2)], [Fraction(2)]
        )
        self.assertEqual(c_true_tie, c_swap_tie)

    def test_chernoff_spectral_disambiguation_and_occlusion_horizon(self) -> None:
        # float checks in this test are non-certificate sanity checks
        m = gaussian_swap_chernoff_margin(0.005)
        self.assertAlmostEqual(0.5 * math.exp(-(m * m) / 8.0), 0.005, places=12)

        # At collision (spatial_sep = 0), orthogonal spectral feature preserves margin
        d_col = joint_spectral_mahalanobis(0.0, 1.0, 150.0, 15.0)
        self.assertAlmostEqual(d_col, 10.0, places=12)
        d_far = joint_spectral_mahalanobis(3.0, 1.0, 150.0, 15.0)
        self.assertGreater(d_far, d_col)

        real_lim, k_max = max_safe_occlusion_steps(
            Fraction(1), Fraction(2), Fraction(10), Fraction(2)
        )
        # (10/2)^2 - 1 = 24 -> 24 / 2 = 12
        self.assertEqual(real_lim, Fraction(12))
        self.assertEqual(k_max, 12)
        self.assertTrue(should_continue_blind_occlusion(12, k_max))
        self.assertFalse(should_continue_blind_occlusion(13, k_max))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            hungarian_two_track_costs([], [], [], [])
        with self.assertRaises(ValueError):
            gaussian_swap_chernoff_margin(0.6)
        with self.assertRaises(ValueError):
            joint_spectral_mahalanobis(1.0, 0.0, 1.0, 1.0)
        with self.assertRaises(ValueError):
            max_safe_occlusion_steps(Fraction(1), Fraction(0), Fraction(5), Fraction(1))
        with self.assertRaises(ValueError):
            should_continue_blind_occlusion(-1, 5)


def _brute_min(cost: list[list[Fraction]]) -> tuple[Fraction, list[tuple[int, ...]]]:
    n = len(cost)
    best = None
    arg: list[tuple[int, ...]] = []
    for p in itertools.permutations(range(n)):
        c = sum((cost[i][p[i]] for i in range(n)), Fraction(0))
        if best is None or c < best:
            best, arg = c, [p]
        elif c == best:
            arg.append(p)
    assert best is not None
    return best, arg


class AssignmentTests(unittest.TestCase):
    def test_hungarian_matches_brute_force_and_dual_certificate(self) -> None:
        rng = random.Random(2026)
        for n in (1, 2, 3, 4, 5, 6):
            for _ in range(25):
                cost = [
                    [Fraction(rng.randint(-5, 9), rng.randint(1, 3)) for _ in range(n)]
                    for _ in range(n)
                ]
                best, arg = _brute_min(cost)
                val, perm, u, v = hungarian(cost)
                self.assertEqual(val, best)
                self.assertIn(tuple(perm), arg)
                # dual feasibility, tightness on the matching, and equal objectives
                for i in range(n):
                    for j in range(n):
                        self.assertLessEqual(u[i] + v[j], cost[i][j])
                    self.assertEqual(cost[i][perm[i]], u[i] + v[perm[i]])
                self.assertEqual(sum(u) + sum(v), best)  # strong duality on the instance

    def test_weak_duality_for_arbitrary_feasible_potentials(self) -> None:
        cost = [[Fraction(3), Fraction(1)], [Fraction(2), Fraction(4)]]
        # u = (0, 0), v = (min column) is dual feasible but not tight: bound <= optimum
        u = [Fraction(0), Fraction(0)]
        v = [Fraction(2), Fraction(1)]
        bound = sum(u) + sum(v)
        for p in itertools.permutations(range(2)):
            self.assertLessEqual(bound, assignment_cost(cost, p))

    def test_ties_and_degenerate(self) -> None:
        cost = [[Fraction(1)] * 3 for _ in range(3)]
        val, _, _, _ = hungarian(cost)
        self.assertEqual(val, 3)
        self.assertEqual(hungarian([[Fraction(-4)]])[0], -4)

    def test_noise_margin_n_targets_bruteforce(self) -> None:
        # points on a line with spacing > 2 r: identity is the unique minimizer; at spacing = 2 r
        # a swap ties (2 targets), exactly as in the Lean statements.
        r = Fraction(1)
        rng = random.Random(5)
        for spacing in (Fraction(21, 10), Fraction(3), Fraction(7)):
            x = [spacing * i for i in range(4)]
            for _ in range(30):
                z = [xi + Fraction(rng.randint(-100, 100), 100) * r for xi in x]
                cost = [[(z[i] - x[j]) ** 2 for j in range(4)] for i in range(4)]
                best, arg = _brute_min(cost)
                self.assertEqual(arg, [(0, 1, 2, 3)])
        x2 = [Fraction(0), 2 * r]
        z2 = [r, r]
        cost2 = [[(z2[i] - x2[j]) ** 2 for j in range(2)] for i in range(2)]
        self.assertEqual(len(_brute_min(cost2)[1]), 2)  # tie at separation exactly 2 r

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            hungarian([])
        with self.assertRaises(ValueError):
            hungarian([[Fraction(1), Fraction(2)]])
        with self.assertRaises(ValueError):
            assignment_cost([[Fraction(1)]], [1])


class OcclusionHorizonTests(unittest.TestCase):
    def test_horizon_matches_iterated_recursion(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            p0 = Fraction(rng.randint(0, 20), rng.randint(1, 4))
            q = Fraction(rng.randint(1, 9), rng.randint(1, 4))
            r = Fraction(rng.randint(1, 30), rng.randint(1, 3))
            kappa = Fraction(rng.randint(1, 5), rng.randint(1, 3))
            safe = [
                k
                for k in range(0, 200)
                if kappa * kappa * occluded_variance(p0, q, k) <= r * r  # square, no sqrt
            ]
            horizon = safe_horizon(p0, q, r, kappa)
            if horizon is None:
                self.assertEqual(safe, [])
            else:
                self.assertEqual(safe, list(range(0, min(horizon, 199) + 1)))
                if horizon < 199:  # K + 1 is unsafe: the floor horizon is attained
                    self.assertGreater(kappa * kappa * occluded_variance(p0, q, horizon + 1), r * r)

    def test_exact_integer_boundary(self) -> None:
        # P0 = 1, Q = 3, kappa = 1, R = 4: P(k) = 1 + 3k <= 16 iff k <= 5 (equality at k = 5)
        self.assertEqual(safe_horizon(Fraction(1), Fraction(3), Fraction(4), Fraction(1)), 5)
        self.assertIsNone(safe_horizon(Fraction(17), Fraction(1), Fraction(4), Fraction(1)))

    def test_blind_cost_dominated_by_abort_beyond_horizon(self) -> None:
        args = (Fraction(1), Fraction(3), Fraction(4), Fraction(1))
        c, pen = Fraction(2), Fraction(10)
        for k in range(0, 5 + 1):
            self.assertEqual(blind_cost(*args, c, pen, k), k * c)
        for k in range(6, 12):
            self.assertEqual(blind_cost(*args, c, pen, k), k * c + pen)
            self.assertGreater(blind_cost(*args, c, pen, k), pen)  # beats abort cost a <= C

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            occluded_variance(Fraction(-1), Fraction(1), 3)
        with self.assertRaises(ValueError):
            safe_horizon(Fraction(0), Fraction(0), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
