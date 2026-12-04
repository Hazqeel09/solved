"""Unit tests for solved.anytime_lockstep."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.anytime_lockstep import (
    anytime_optimal_stop,
    clamped_normalized_score,
    lockstep_snapped_time,
    proportional_time_allocation,
)


class AnytimeLockstepTests(unittest.TestCase):
    def test_lockstep_anytime_clamped_and_alloc(self) -> None:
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


if __name__ == "__main__":
    unittest.main()
