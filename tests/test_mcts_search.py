"""Tests for UCB1 pull ceilings, pseudo-regret, discounted rollout tails, and verifier Bayes lift."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.mcts_search import (
    bandit_pseudo_regret,
    rollout_discount_tail_bound,
    ucb_suboptimal_pull_ceiling,
    verifier_posterior_precision,
)


class MCTSSearchTests(unittest.TestCase):
    def test_ucb_ceiling_regret_and_discount_tail(self) -> None:
        cap = ucb_suboptimal_pull_ceiling(Fraction(1), Fraction(10), Fraction(1, 2))
        self.assertEqual(cap, Fraction(160))

        reg = bandit_pseudo_regret(
            [Fraction(80), Fraction(15), Fraction(5)],
            [Fraction(4, 5), Fraction(3, 5), Fraction(1, 5)],
        )
        # 80*0 + 15*(1/5) + 5*(3/5) = 6
        self.assertEqual(reg, Fraction(6))

        fin = rollout_discount_tail_bound(Fraction(1, 2), Fraction(4), depth=3, horizon_k=2)
        inf = rollout_discount_tail_bound(Fraction(1, 2), Fraction(4), depth=3)
        self.assertEqual(inf, Fraction(1))
        self.assertEqual(fin, Fraction(3, 4))
        self.assertLess(fin, inf)

    def test_verifier_bayes_lift_and_validation(self) -> None:
        prec, lifts = verifier_posterior_precision(Fraction(1, 5), Fraction(9, 10), Fraction(1, 10))
        self.assertTrue(lifts)
        self.assertEqual(prec, Fraction(9, 13))
        _, lifts_bad = verifier_posterior_precision(
            Fraction(1, 5), Fraction(1, 10), Fraction(2, 10)
        )
        self.assertFalse(lifts_bad)

        with self.assertRaises(ValueError):
            ucb_suboptimal_pull_ceiling(Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            bandit_pseudo_regret([], [])
        with self.assertRaises(ValueError):
            rollout_discount_tail_bound(Fraction(1), Fraction(1), depth=1)
        with self.assertRaises(ValueError):
            verifier_posterior_precision(Fraction(0), Fraction(1), Fraction(0))


if __name__ == "__main__":
    unittest.main()
