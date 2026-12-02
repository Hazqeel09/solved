"""Tests for Bradley-Terry / Elo transitivity, cycle impossibility, convexity, and sample walls."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.bradley_terry import (
    bt_nll_and_derivatives,
    bt_win_prob,
    elo_min_samples_floor,
    elo_step_stats,
)


class BradleyTerryTests(unittest.TestCase):
    def test_transitivity_and_intransitive_cycle_wall(self) -> None:
        r1, r2, r3 = 1.8, 0.5, -0.7
        p12, p23, p13 = bt_win_prob(r1, r2), bt_win_prob(r2, r3), bt_win_prob(r1, r3)
        self.assertAlmostEqual(p12 + bt_win_prob(r2, r1), 1.0, places=12)

        def logit(p: float) -> float:
            return math.log(p / (1.0 - p))

        self.assertAlmostEqual(logit(p13), logit(p12) + logit(p23), places=12)
        # No triple can have all three cyclic probabilities > 0.5
        for triple in ((0.0, 0.0, 0.0), (1.0, 2.0, 3.0), (5.0, -1.0, 2.0)):
            a, b, c = triple
            self.assertLessEqual(min(bt_win_prob(a, b), bt_win_prob(b, c), bt_win_prob(c, a)), 0.5)

    def test_nll_convexity_sample_wall_and_elo_drift(self) -> None:
        eps = 1e-6
        _, d1, d2 = bt_nll_and_derivatives(0.7)
        n_p, d1_p, _ = bt_nll_and_derivatives(0.7 + eps)
        n_m, d1_m, _ = bt_nll_and_derivatives(0.7 - eps)
        self.assertAlmostEqual(d1, (n_p - n_m) / (2.0 * eps), places=8)
        self.assertAlmostEqual(d2, (d1_p - d1_m) / (2.0 * eps), places=8)
        self.assertGreater(d2, 0.0)
        self.assertLessEqual(d2, 0.25)

        # Sample complexity scales as 1/Delta^2
        n1 = elo_min_samples_floor(0.2, 0.05)
        n2 = elo_min_samples_floor(0.1, 0.05)
        self.assertAlmostEqual(n2 / n1, 4.0, places=12)

        drift, var = elo_step_stats(Fraction(32), Fraction(1, 2), Fraction(3, 4))
        self.assertEqual(drift, Fraction(8))
        self.assertEqual(var, Fraction(192))
        self.assertLessEqual(var, Fraction(32 * 32, 4))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            elo_min_samples_floor(0.0, 0.05)
        with self.assertRaises(ValueError):
            elo_min_samples_floor(0.5, 0.5)
        with self.assertRaises(ValueError):
            elo_step_stats(Fraction(0), Fraction(1, 2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            elo_step_stats(Fraction(10), Fraction(1), Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
