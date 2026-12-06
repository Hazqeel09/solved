"""Unit tests for solved.anytime_lockstep."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.anytime_lockstep import (
    anytime_optimal_stop,
    clamped_normalized_score,
    clipped_waterfilling,
    lockstep_snapped_time,
    proportional_time_allocation,
    total_quality,
    waterfilling_allocation,
)


class AnytimeLockstepTests(unittest.TestCase):
    def test_lockstep_anytime_clamped_and_alloc(self) -> None:
        # The float parts (anytime stop, log utilities) are non-certificate sanity checks.
        delta = Fraction(1, 20)
        for t in (Fraction(0), Fraction(1, 100), Fraction(1, 20), Fraction(7, 50)):
            snapped = lockstep_snapped_time(t, delta)
            self.assertLessEqual(t, snapped)
            self.assertLess(snapped, t + delta)

        t_s, u_s = anytime_optimal_stop(10.0, 2.0, 4.0)
        self.assertGreater(t_s, 0.0)
        for t_try in (0.0, 0.2, t_s - 0.1, t_s + 0.1, 3.0):
            u_try = 10.0 * (1.0 - math.exp(-2.0 * t_try)) - 4.0 * t_try
            self.assertLessEqual(u_try, u_s + 1e-12)
        t0, u0 = anytime_optimal_stop(1.0, 2.0, 3.0)
        self.assertEqual((t0, u0), (0.0, 0.0))

        f, r = Fraction(10), Fraction(30)
        sx = clamped_normalized_score(Fraction(15), f, r)
        sy = clamped_normalized_score(Fraction(35), f, r)
        self.assertLessEqual(abs(sx - sy), abs(Fraction(15) - Fraction(35)) / (r - f))

        weights = [Fraction(1), Fraction(2), Fraction(3)]
        t_opt = proportional_time_allocation(weights, Fraction(12))
        self.assertEqual(t_opt, [Fraction(2), Fraction(4), Fraction(6)])
        u_opt = sum(float(w) * math.log(float(ti)) for w, ti in zip(weights, t_opt))
        u_alt = sum(float(w) * math.log(float(ti)) for w, ti in zip(weights, [4, 4, 4]))
        self.assertGreater(u_opt, u_alt)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            lockstep_snapped_time(Fraction(-1), Fraction(1))
        with self.assertRaises(ValueError):
            anytime_optimal_stop(0.0, 1.0, 1.0)
        with self.assertRaises(ValueError):
            clamped_normalized_score(Fraction(1), Fraction(5), Fraction(5))
        with self.assertRaises(ValueError):
            proportional_time_allocation([Fraction(0)], Fraction(10))


class WaterfillingTests(unittest.TestCase):
    """Float sanity checks (non-certificate); the proofs are in Lean."""

    def _best_on_grid(self, q, lam, budget, step):
        n = int(round(budget / step))
        best = -1e300
        for a in range(n + 1):
            for b in range(n + 1 - a):
                t = [a * step, b * step, (n - a - b) * step]
                best = max(best, total_quality(q, lam, t))
        return best

    def test_waterfilling_beats_every_grid_allocation(self) -> None:
        q, lam, mu = [5.0, 3.0, 8.0], [1.0, 2.0, 0.5], 0.9
        t_star = waterfilling_allocation(q, lam, mu)
        self.assertTrue(all(x >= 0 for x in t_star))
        budget = sum(t_star)
        best_grid = self._best_on_grid(q, lam, budget, budget / 60)
        self.assertGreaterEqual(total_quality(q, lam, t_star) + 1e-12, best_grid)

    def test_equal_marginal_return(self) -> None:
        q, lam, mu = [5.0, 3.0, 8.0], [1.0, 2.0, 0.5], 0.9
        for qi, li, ti in zip(q, lam, waterfilling_allocation(q, lam, mu)):
            self.assertAlmostEqual(qi * li * math.exp(-li * ti), mu, places=12)

    def test_perturbation_strictly_worse(self) -> None:
        q, lam, mu = [4.0, 6.0], [1.0, 0.7], 0.5
        t = waterfilling_allocation(q, lam, mu)
        base = total_quality(q, lam, t)
        rng = random.Random(3)
        for _ in range(100):
            d = rng.uniform(-0.5, 0.5)
            if abs(d) < 1e-3:
                continue
            self.assertLess(total_quality(q, lam, [t[0] + d, t[1] - d]), base)

    def test_log_allocation_brute_force(self) -> None:
        w, budget, step = [1, 2, 3], 6.0, 0.1
        n = int(round(budget / step))
        best, arg = -1e300, None
        for a, b in itertools.product(range(1, n), repeat=2):
            c = n - a - b
            if c < 1:
                continue
            t = [a * step, b * step, c * step]
            val = sum(wi * math.log(ti) for wi, ti in zip(w, t))
            if val > best:
                best, arg = val, t
        prop = [
            float(x) for x in proportional_time_allocation([Fraction(x) for x in w], Fraction(6))
        ]
        for x, y in zip(arg, prop):
            self.assertAlmostEqual(x, y, places=9)

    def test_unique_stop_and_boundary(self) -> None:
        t_s, u_s = anytime_optimal_stop(10.0, 2.0, 4.0)
        for t in (t_s - 1e-3, t_s + 1e-3):
            self.assertLess(10.0 * (1 - math.exp(-2.0 * t)) - 4.0 * t, u_s)
        # Boundary lam*Q == L: the unique maximizer on t >= 0 is 0.
        self.assertEqual(anytime_optimal_stop(2.0, 3.0, 6.0), (0.0, 0.0))
        for t in (0.01, 0.5, 2.0):
            self.assertLess(2.0 * (1 - math.exp(-3.0 * t)) - 6.0 * t, 0.0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            waterfilling_allocation([1.0], [1.0, 2.0], 1.0)
        with self.assertRaises(ValueError):
            waterfilling_allocation([1.0], [1.0], 0.0)
        with self.assertRaises(ValueError):
            waterfilling_allocation([], [], 1.0)
        with self.assertRaises(ValueError):
            total_quality([1.0], [1.0], [])

    def test_clipped_waterfilling_when_unclipped_is_infeasible(self) -> None:
        # Task 2 has lam*q = 0.4 < mu = 1, so its unclipped t* is negative; the clipped
        # allocation gives it 0 and is the best point on the nonnegative simplex grid.
        q, lam, mu = [5.0, 0.4, 8.0], [1.0, 1.0, 0.5], 1.0
        raw = waterfilling_allocation(q, lam, mu)
        self.assertLess(raw[1], 0.0)
        clipped = clipped_waterfilling(q, lam, mu)
        self.assertEqual(clipped[1], 0.0)
        budget = sum(clipped)
        step = budget / 80
        n = 80
        best = -1e300
        for a in range(n + 1):
            for b in range(n + 1 - a):
                t = [a * step, b * step, (n - a - b) * step]
                v = total_quality(q, lam, t)
                best = max(best, v)
        self.assertGreaterEqual(total_quality(q, lam, clipped) + 1e-12, best)
        # The unclipped point is not a feasible allocation (negative time).
        self.assertLess(min(raw), 0.0)


if __name__ == "__main__":
    unittest.main()
