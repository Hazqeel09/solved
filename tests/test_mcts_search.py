"""Tests for UCB1 on reward tables, fail-soft alpha-beta, rollout tails and the verifier lift.

Oracles: an exact simulation of UCB1 on deterministic reward tables (pull counts are compared with
the proved good-event bound, which is only asserted when the good event is certified), brute-force
minimax versus alpha-beta on random trees, and exact Bayes posteriors from enumerated outcomes.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction
from itertools import product

from solved.mcts_search import (
    NEG_INF,
    POS_INF,
    alphabeta,
    bandit_pseudo_regret,
    empirical_mean,
    good_event_certified,
    minimax_value,
    negamax,
    pull_counts,
    rollout_discount_tail_bound,
    tree_depth,
    ucb1_play,
    ucb1_pull_bound,
    ucb1_regret_bound,
    ucb_suboptimal_pull_ceiling,
    validate_uniform,
    verifier_posterior_precision,
    window_spec_holds,
)


def bresenham_row(num: int, den: int, length: int) -> list[Fraction]:
    """Reward sequence with 0/1 entries and prefix means within 1/s below num/den."""
    return [Fraction((s + 1) * num // den - s * num // den) for s in range(length)]


def random_tree(rng: random.Random, depth: int, max_branch: int = 3) -> object:
    if depth == 0:
        return rng.randint(-4, 4)
    return [random_tree(rng, depth - 1, max_branch) for _ in range(rng.randint(0, max_branch))]


class UCB1Tests(unittest.TestCase):
    def check_run(self, table: list[list[Fraction]], mu: list[Fraction], horizon: int) -> None:
        k = len(table)
        plays = ucb1_play(table, horizon)
        self.assertEqual(len(plays), horizon)
        self.assertEqual(plays[: min(k, horizon)], list(range(min(k, horizon))))
        self.assertTrue(good_event_certified(table, mu, horizon))
        top = max(mu)
        counts = pull_counts(plays, k)
        self.assertEqual(sum(counts), horizon)
        for i in range(k):
            gap = top - mu[i]
            if gap > 0:
                hi = ucb1_pull_bound(gap, horizon)
                self.assertLessEqual(counts[i], hi)
        gaps = [top - m for m in mu if m < top]
        regret = sum((top - mu[a] for a in plays), Fraction(0))
        # the regret computed per round equals the pull-count form
        self.assertEqual(regret, bandit_pseudo_regret([Fraction(c) for c in counts], mu))
        if gaps:
            hi = ucb1_regret_bound(gaps, horizon)
            self.assertLessEqual(regret, hi)

    def test_bresenham_tables_satisfy_good_event_and_bound(self) -> None:
        horizon = 120
        for means in [
            [(3, 5), (2, 5)],
            [(9, 10), (1, 2), (1, 10)],
            [(1, 2), (1, 2), (1, 4)],
            [(7, 10), (3, 5), (1, 2), (1, 5)],
        ]:
            table = [bresenham_row(a, b, horizon) for a, b in means]
            mu = [Fraction(a, b) for a, b in means]
            self.check_run(table, mu, horizon)

    def test_several_horizons_on_one_instance(self) -> None:
        means = [(4, 5), (3, 5), (1, 5)]
        table = [bresenham_row(a, b, 150) for a, b in means]
        mu = [Fraction(a, b) for a, b in means]
        for horizon in (4, 5, 10, 33, 150):
            self.check_run([r[:horizon] for r in table], mu, horizon)

    def test_play_matches_hand_simulation_small(self) -> None:
        # two arms; arm0 gives 1,1,1,... ; arm1 gives 0,0,0,...
        table = [[Fraction(1)] * 6, [Fraction(0)] * 6]
        self.assertEqual(ucb1_play(table, 6), [0, 1, 0, 0, 0, 0])

    def test_random_tables_bound_when_good_event_certified(self) -> None:
        rng = random.Random(20261206)
        certified = 0
        for _ in range(40):
            k = rng.randint(2, 4)
            horizon = 60
            ps = [
                rng.choice([Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5)])
                for _ in range(k)
            ]
            table = [
                bresenham_row(p.numerator, p.denominator, horizon)
                if rng.random() < 0.7
                else [Fraction(rng.random() < float(p)) for _ in range(horizon)]
                for p in ps
            ]
            mu = ps
            plays = ucb1_play(table, horizon)
            if good_event_certified(table, mu, horizon):
                certified += 1
                counts = pull_counts(plays, k)
                top = max(mu)
                for i in range(k):
                    if mu[i] < top:
                        hi = ucb1_pull_bound(top - mu[i], horizon)
                        self.assertLessEqual(counts[i], hi)
        self.assertGreater(certified, 5)

    def test_good_event_can_fail(self) -> None:
        # arm 0 yields only zeros although its declared mean is 1: |m - mu| = 1 > sqrt(2 ln t / s)
        table = [[Fraction(0)] * 30, [Fraction(0)] * 30]
        self.assertFalse(good_event_certified(table, [Fraction(1), Fraction(0)], 30))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ucb1_play([], 3)
        with self.assertRaises(ValueError):
            ucb1_play([[Fraction(0)]], 3)
        with self.assertRaises(ValueError):
            ucb1_play([[Fraction(0)]], 0)
        with self.assertRaises(ValueError):
            pull_counts([0, 5], 2)
        with self.assertRaises(ValueError):
            empirical_mean([Fraction(1)], 0)
        with self.assertRaises(ValueError):
            ucb1_pull_bound(Fraction(0), 5)
        with self.assertRaises(ValueError):
            good_event_certified([[Fraction(0)] * 5], [Fraction(0), Fraction(0)], 5)

    def test_algebraic_threshold_and_regret_identity(self) -> None:
        self.assertEqual(
            ucb_suboptimal_pull_ceiling(Fraction(1), Fraction(10), Fraction(1, 2)), 160
        )
        self.assertEqual(
            bandit_pseudo_regret(
                [Fraction(80), Fraction(15), Fraction(5)],
                [Fraction(4, 5), Fraction(3, 5), Fraction(1, 5)],
            ),
            Fraction(6),
        )
        with self.assertRaises(ValueError):
            bandit_pseudo_regret([], [])
        with self.assertRaises(ValueError):
            ucb_suboptimal_pull_ceiling(Fraction(1), Fraction(1), Fraction(0))


class AlphaBetaTests(unittest.TestCase):
    def test_full_window_equals_minimax_random_trees(self) -> None:
        rng = random.Random(7)
        for _ in range(400):
            depth = rng.randint(0, 4)
            tree = random_tree(rng, depth)
            value, _ = alphabeta(tree, depth=depth)
            self.assertEqual(value, negamax(tree, depth))
            self.assertEqual(value, minimax_value(tree, depth))

    def test_window_specification_random_trees_and_windows(self) -> None:
        rng = random.Random(11)
        for _ in range(600):
            depth = rng.randint(0, 4)
            tree = random_tree(rng, depth)
            a = Fraction(rng.randint(-6, 5))
            b = a + rng.randint(1, 6)
            v = negamax(tree, depth)
            g, _ = alphabeta(tree, a, b, depth)
            self.assertTrue(window_spec_holds(v, a, b, g), (tree, a, b, v, g))

    def test_infinite_endpoints_windows(self) -> None:
        rng = random.Random(5)
        for _ in range(100):
            depth = rng.randint(1, 3)
            tree = random_tree(rng, depth)
            a = Fraction(rng.randint(-5, 5))
            for lo, hi in [(NEG_INF, a), (a, POS_INF)]:
                g, _ = alphabeta(tree, lo, hi, depth)
                self.assertTrue(window_spec_holds(negamax(tree, depth), lo, hi, g))

    def test_pruning_visits_fewer_leaves_sometimes_and_never_more(self) -> None:
        rng = random.Random(3)
        fewer = 0
        for _ in range(200):
            tree = random_tree(rng, 3, 4)
            _, visited = alphabeta(tree, depth=3)
            total = _count_leaves(tree)
            self.assertLessEqual(visited, total)
            fewer += visited < total
        self.assertGreater(fewer, 0)

    def test_exhaustive_depth_two_binary_trees(self) -> None:
        for leaves in product(range(-2, 3), repeat=4):
            tree = [[leaves[0], leaves[1]], [leaves[2], leaves[3]]]
            expected = max(min(leaves[0], leaves[1]), min(leaves[2], leaves[3]))
            self.assertEqual(alphabeta(tree)[0], expected)

    def test_edge_cases_and_validation(self) -> None:
        self.assertEqual(alphabeta(5)[0], 5)
        self.assertEqual(alphabeta([])[0], NEG_INF)
        self.assertEqual(negamax([[]]), POS_INF)
        self.assertEqual(negamax([[], [1, 2]], 2), POS_INF)
        self.assertEqual(negamax([[3], [1, 2]], 2), 3)
        with self.assertRaises(ValueError):
            validate_uniform([[1], 2], 2)
        with self.assertRaises(ValueError):
            alphabeta([1, [2]])
        with self.assertRaises(ValueError):
            alphabeta([1], Fraction(1), Fraction(1))
        self.assertEqual(tree_depth([[1, 2], [3]]), 2)


def _count_leaves(tree: object) -> int:
    if not isinstance(tree, list):
        return 1
    return sum(_count_leaves(c) for c in tree)


class RolloutAndVerifierTests(unittest.TestCase):
    def test_rollout_tail_against_explicit_sum(self) -> None:
        gamma, r_max = Fraction(1, 2), Fraction(4)
        for depth, k in [(0, 0), (3, 2), (3, 10), (5, 1)]:
            explicit = sum((r_max * gamma ** (depth + j) for j in range(k)), Fraction(0))
            self.assertEqual(rollout_discount_tail_bound(gamma, r_max, depth, k), explicit)
            self.assertLessEqual(explicit, rollout_discount_tail_bound(gamma, r_max, depth))
        self.assertEqual(rollout_discount_tail_bound(gamma, r_max, 3), Fraction(1))
        with self.assertRaises(ValueError):
            rollout_discount_tail_bound(Fraction(1), Fraction(1), depth=1)
        with self.assertRaises(ValueError):
            rollout_discount_tail_bound(gamma, r_max, 1, -1)

    def test_verifier_posterior_by_enumeration(self) -> None:
        # joint distribution over (pass?, verifier says accept?) enumerated explicitly
        p, tpr, fpr = Fraction(1, 5), Fraction(9, 10), Fraction(1, 10)
        joint = {
            (True, True): p * tpr,
            (True, False): p * (1 - tpr),
            (False, True): (1 - p) * fpr,
            (False, False): (1 - p) * (1 - fpr),
        }
        accepted = joint[(True, True)] + joint[(False, True)]
        prec, lifts = verifier_posterior_precision(p, tpr, fpr)
        self.assertEqual(prec, joint[(True, True)] / accepted)
        self.assertEqual(prec, Fraction(9, 13))
        self.assertTrue(lifts)

    def test_lift_iff_fpr_below_tpr_grid(self) -> None:
        for p in (Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)):
            for tpr in (Fraction(1, 10), Fraction(1, 2), Fraction(1)):
                for fpr in (Fraction(0), Fraction(1, 10), Fraction(1, 2), Fraction(1)):
                    _, lifts = verifier_posterior_precision(p, tpr, fpr)
                    self.assertEqual(lifts, fpr < tpr)

    def test_verifier_validation(self) -> None:
        with self.assertRaises(ValueError):
            verifier_posterior_precision(Fraction(0), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            verifier_posterior_precision(Fraction(1, 2), Fraction(0), Fraction(0))


if __name__ == "__main__":
    unittest.main()
