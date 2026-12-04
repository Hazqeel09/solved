"""Unit tests for solved.fed_compress."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.fed_compress import (
    client_drift_decomposition,
    error_feedback_ball_radius,
    optimal_local_steps,
    topk_tail_ratio,
)


class FedCompressTests(unittest.TestCase):
    def test_topk_drift_feedback_and_pareto(self) -> None:
        vec = [Fraction(5), Fraction(-3), Fraction(1), Fraction(2), Fraction(-4)]
        for k in range(len(vec) + 1):
            disc, ceil = topk_tail_ratio(vec, k)
            self.assertLessEqual(disc, ceil)

        grads = [
            [Fraction(1), Fraction(3)],
            [Fraction(3), Fraction(1)],
            [Fraction(2), Fraction(5)],
        ]
        tot, mean_p, drift_p = client_drift_decomposition(grads)
        self.assertEqual(tot, mean_p + drift_p)
        self.assertGreater(drift_p, 0)

        rad = error_feedback_ball_radius(Fraction(1, 4), Fraction(2))
        self.assertEqual(rad, Fraction(6))
        self.assertEqual((Fraction(3, 4)) * (rad + Fraction(2)), rad)

        h_star, min_cost = optimal_local_steps(9.0, 4.0)
        self.assertAlmostEqual(h_star, 1.5, places=14)
        self.assertAlmostEqual(min_cost, 12.0, places=14)
        for h in (0.5, 1.0, 3.0):
            self.assertGreater(9.0 / h + 4.0 * h, min_cost)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            topk_tail_ratio([], 0)
        with self.assertRaises(ValueError):
            client_drift_decomposition([])
        with self.assertRaises(ValueError):
            error_feedback_ball_radius(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            optimal_local_steps(0.0, 1.0)


if __name__ == "__main__":
    unittest.main()
