"""Unit tests for solved.contrastive_info."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.contrastive_info import (
    ewc_pareto_optimum,
    infonce_loss,
    kv_cache_logit_drift_bound,
)


class ContrastiveInfoTests(unittest.TestCase):
    def test_infonce_ewc_and_kv_drift(self) -> None:
        loss_tie, log_k = infonce_loss([2.0, 2.0, 2.0, 2.0], 0)
        self.assertAlmostEqual(loss_tie, log_k, places=14)
        loss_good, _ = infonce_loss([5.0, 1.0, 0.5, -1.0], 0)
        self.assertGreaterEqual(loss_good, 0.0)
        self.assertLess(loss_good, log_k)

        th_star, j_min = ewc_pareto_optimum(Fraction(3), Fraction(1), Fraction(0), Fraction(4))
        self.assertEqual(th_star, Fraction(3))
        self.assertEqual(j_min, Fraction(6))
        for th in (Fraction(0), Fraction(2), Fraction(4)):
            j_th = Fraction(3, 2) * (th - 4) ** 2 + Fraction(1, 2) * th**2
            self.assertGreater(j_th, j_min)

        self.assertAlmostEqual(kv_cache_logit_drift_bound(2.0, 0.5, 64), 0.125, places=14)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            infonce_loss([], 0)
        with self.assertRaises(ValueError):
            ewc_pareto_optimum(Fraction(0), Fraction(1), Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            kv_cache_logit_drift_bound(-1.0, 0.1, 16)


if __name__ == "__main__":
    unittest.main()
