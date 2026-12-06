"""Tests for results/cohort-classification-cost and solved/classification_cost.py.

All probabilities are exact ``Fraction`` values; transcendental quantities are ``mpmath.iv``
enclosures. An inequality ``x <= y`` between enclosures is *not refuted* when ``x.a <= y.b``
(the lower end of ``x`` is below the upper end of ``y``) and *certified* when ``x.b <= y.a``.
"""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.classification_cost import (
    Leaf,
    Node,
    arm_error_rate,
    bin_kl_iv,
    boundary_error_rate_iv,
    cost_ratio_iv,
    decomposition_rhs_iv,
    enumerate_trees,
    equal_allocation_per_arm,
    expected_decision,
    expected_pulls,
    family_correct_probability,
    fin_kl_iv,
    gaussian_boundary_kl,
    hoeffding_bernoulli_tail_exact,
    path_distribution,
    product_separable_cost_lower_iv,
    subgaussian_tail_bound_iv,
    sym_kl_boundary_iv,
    sym_kl_iv,
    total_cost_all_null,
    trajectory_kl_iv,
    validate_tree,
    worst_family_correct_probability,
)

F = Fraction


def not_refuted_le(x, y) -> bool:
    return x.a <= y.b


def certified_le(x, y) -> bool:
    return x.b <= y.a


def overlap(x, y) -> bool:
    return x.a <= y.b and y.a <= x.b


LEAVES = (F(0), F(1, 2), F(1))


class TreeBasicsTests(unittest.TestCase):
    def test_expected_values_hand_computed(self) -> None:
        # pull arm 0; on outcome 1 stop with 1, on outcome 0 pull arm 1 then stop with 0 / 1/2
        tree = Node(0, (Node(1, (Leaf(F(0)), Leaf(F(1, 2)))), Leaf(F(1))))
        env = [[F(1, 4), F(3, 4)], [F(1, 3), F(2, 3)]]
        self.assertEqual(expected_pulls(tree, env, 0), F(1))
        self.assertEqual(expected_pulls(tree, env, 1), F(1, 4))
        # 1/4 * (1/3 * 0 + 2/3 * 1/2) + 3/4 * 1
        self.assertEqual(expected_decision(tree, env), F(1, 4) * F(1, 3) + F(3, 4))
        self.assertEqual(sum(pr for _, pr, _ in path_distribution(tree, env)), 1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            validate_tree(Leaf(F(3, 2)), 1, 2)
        with self.assertRaises(ValueError):
            validate_tree(Node(2, (Leaf(F(0)), Leaf(F(1)))), 2, 2)
        with self.assertRaises(ValueError):
            validate_tree(Node(0, (Leaf(F(0)),)), 1, 2)
        with self.assertRaises(TypeError):
            sym_kl_iv(0.1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sym_kl_iv(F(0))
        with self.assertRaises(ValueError):
            sym_kl_iv(F(3, 5))
        with self.assertRaises(ValueError):
            boundary_error_rate_iv(0, F(1, 10))
        with self.assertRaises(ValueError):
            boundary_error_rate_iv(3, F(1, 2))
        with self.assertRaises(ValueError):
            fin_kl_iv([F(1, 2), F(1, 2)], [F(1), F(0)])
        with self.assertRaises(ValueError):
            gaussian_boundary_kl(F(0), F(1))
        with self.assertRaises(ValueError):
            equal_allocation_per_arm(3, F(1, 2), F(1), F(1))


class TransportationLemmaOracleTests(unittest.TestCase):
    """Exhaustive: every decision tree of depth <= 2 over 2 arms and 2 outcomes."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.trees = enumerate_trees(2, 2, 2, LEAVES)

    def test_tree_count(self) -> None:
        # distinct trees of depth <= 2 (3 leaves; 21 of depth <= 1)
        self.assertEqual(len(self.trees), 885)

    def test_decomposition_and_transportation_for_every_tree(self) -> None:
        pairs = [
            ([[F(1, 2), F(1, 2)], [F(1, 3), F(2, 3)]], [[F(1, 4), F(3, 4)], [F(1, 2), F(1, 2)]]),
            ([[F(1, 5), F(4, 5)], [F(1, 5), F(4, 5)]], [[F(3, 5), F(2, 5)], [F(1, 5), F(4, 5)]]),
            ([[F(0), F(1)], [F(1, 2), F(1, 2)]], [[F(1, 10), F(9, 10)], [F(2, 5), F(3, 5)]]),
        ]
        checked = 0
        for env, env2 in pairs:
            for tree in self.trees:
                lhs_traj = trajectory_kl_iv(tree, env, env2)
                rhs = decomposition_rhs_iv(tree, env, env2)
                self.assertTrue(overlap(lhs_traj, rhs), (tree, env, env2))
                d, d2 = expected_decision(tree, env), expected_decision(tree, env2)
                if 0 < d2 < 1:
                    lhs = bin_kl_iv(d, d2)
                    self.assertTrue(not_refuted_le(lhs, rhs), (tree, lhs, rhs))
                    checked += 1
        self.assertGreater(checked, 1000)

    def test_randomized_deeper_trees(self) -> None:
        rng = random.Random(20261206)

        def rand_tree(depth: int):
            if depth == 0 or rng.random() < 0.25:
                return Leaf(F(rng.randint(0, 8), 8))
            return Node(rng.randrange(3), tuple(rand_tree(depth - 1) for _ in range(3)))

        def rand_law(zero_ok: bool) -> list[Fraction]:
            raw = [rng.randint(0 if zero_ok else 1, 6) for _ in range(3)]
            if sum(raw) == 0:
                raw[0] = 1
            return [F(x, sum(raw)) for x in raw]

        for _ in range(40):
            tree = rand_tree(3)
            env = [rand_law(True) for _ in range(3)]
            env2 = [rand_law(False) for _ in range(3)]
            self.assertTrue(
                overlap(trajectory_kl_iv(tree, env, env2), decomposition_rhs_iv(tree, env, env2))
            )
            d, d2 = expected_decision(tree, env), expected_decision(tree, env2)
            if 0 < d2 < 1:
                self.assertTrue(
                    not_refuted_le(bin_kl_iv(d, d2), decomposition_rhs_iv(tree, env, env2))
                )


class SingleArmAndProductSeparableOracleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.trees = enumerate_trees(1, 2, 2, LEAVES)
        cls.null = [F(9, 10), F(1, 10)]
        cls.alt = [F(1, 10), F(9, 10)]
        cls.kl = fin_kl_iv(cls.null, cls.alt)

    def test_single_arm_lower_bound_every_tree(self) -> None:
        self.assertEqual(len(self.trees), 147)
        considered = 0
        for tree in self.trees:
            eps = arm_error_rate(tree, self.null, self.alt)
            e1 = expected_decision(tree, [self.alt])
            if not (0 < eps < F(1, 2)) or e1 >= 1:
                continue
            considered += 1
            pulls = expected_pulls(tree, [self.null], 0)
            lhs = sym_kl_iv(eps)
            rhs = iv.mpf(pulls.numerator) / pulls.denominator * self.kl
            self.assertTrue(not_refuted_le(lhs, rhs), (tree, eps))
        self.assertGreater(considered, 10)

    def test_single_arm_bound_has_slack_and_is_never_zero_pulls_for_small_error(self) -> None:
        # A protocol that never samples cannot beat error 1/2.
        for v in LEAVES:
            self.assertGreaterEqual(arm_error_rate(Leaf(v), self.null, self.alt), F(1, 2))

    def test_product_separable_cost_lower_every_pair_of_trees(self) -> None:
        """Brute-force oracle for Lean ``product_separable_cost_lower`` with N = 2."""
        delta = F(2, 5)
        stats = []
        for t in self.trees:
            stats.append(
                (
                    expected_decision(t, [self.null]),
                    expected_decision(t, [self.alt]),
                    expected_pulls(t, [self.null], 0),
                )
            )
        # d is the arm KL (identical for both arms): cost bound = (N/d) symKL(eps*)
        eps_star_bound = 2 / self.kl * sym_kl_boundary_iv(2, delta)
        feasible = 0
        for i, j in itertools.product(range(len(self.trees)), repeat=2):
            (e_i, ep_i, n_i), (e_j, ep_j, n_j) = stats[i], stats[j]
            if ep_i >= 1 or ep_j >= 1:
                continue
            worst = min(a * b for a in (1 - e_i, ep_i) for b in (1 - e_j, ep_j))
            if worst < 1 - delta:
                continue
            feasible += 1
            cost_iv = iv.mpf((n_i + n_j).numerator) / (n_i + n_j).denominator
            self.assertTrue(not_refuted_le(eps_star_bound, cost_iv), (i, j, n_i + n_j))
        self.assertGreater(feasible, 0)
        # the closed-form helpers agree with the arithmetic used in the loop on a sample
        pair = [self.trees[40], self.trees[100]]
        s0, s1 = stats[40], stats[100]
        self.assertEqual(
            worst_family_correct_probability(pair, [self.null] * 2, [self.alt] * 2),
            min(a * b for a in (1 - s0[0], s0[1]) for b in (1 - s1[0], s1[1])),
        )
        self.assertEqual(total_cost_all_null(pair, [self.null] * 2), s0[2] + s1[2])

    def test_family_correct_probability_is_product_over_configurations(self) -> None:
        t = Node(0, (Leaf(F(0)), Leaf(F(1))))
        trees = [t, t]
        p_null = family_correct_probability(trees, [self.null] * 2, [self.alt] * 2, (False, False))
        # correct under null = 1 - E[dec] = 1 - 1/10 = 9/10 per arm
        self.assertEqual(p_null, F(81, 100))
        p_alt = family_correct_probability(trees, [self.null] * 2, [self.alt] * 2, (True, True))
        self.assertEqual(p_alt, F(81, 100))
        mixed = family_correct_probability(trees, [self.null] * 2, [self.alt] * 2, (False, True))
        self.assertEqual(mixed, F(81, 100))
        self.assertEqual(
            worst_family_correct_probability(trees, [self.null] * 2, [self.alt] * 2), F(81, 100)
        )


class ConvexityAndComparisonTests(unittest.TestCase):
    def test_symkl_strictly_decreasing_and_convex_on_grid(self) -> None:
        grid = [F(k, 200) for k in range(1, 101)]
        vals = [sym_kl_iv(e) for e in grid]
        for a, b in zip(vals, vals[1:]):
            self.assertTrue(certified_le(b, a))
        for i in range(1, len(grid) - 1):
            # midpoint convexity on an equispaced grid: f(x_i) <= (f(x_{i-1}) + f(x_{i+1})) / 2
            self.assertTrue(not_refuted_le(vals[i], (vals[i - 1] + vals[i + 1]) / 2))
        self.assertEqual(sym_kl_iv(F(1, 2)).a, 0)  # symKL(1/2) = 0 boundary value

    def test_boundary_error_rate_bounds_and_symkl_below_log(self) -> None:
        for n in (1, 2, 3, 10, 100, 1000):
            for delta in (F(1, 100), F(1, 20), F(1, 5), F(2, 5), F(49, 100)):
                eps = boundary_error_rate_iv(n, delta)
                lo = iv.mpf(delta.numerator) / (delta.denominator * n)
                hi = -iv.log(1 - iv.mpf(delta.numerator) / delta.denominator) / n
                self.assertTrue(certified_le(lo, eps) or overlap(lo, eps))
                self.assertTrue(certified_le(eps, hi) or overlap(eps, hi))
                sk = sym_kl_boundary_iv(n, delta)
                log_ratio = iv.log(iv.mpf(n) * delta.denominator / delta.numerator)
                self.assertTrue(certified_le(sk, log_ratio))
        # N = 1: eps* = delta exactly
        d = F(1, 7)
        eps = boundary_error_rate_iv(1, d)
        self.assertTrue(overlap(eps, iv.mpf(1) / 7))

    def test_cost_lower_bound_helper_matches_definition(self) -> None:
        lhs = product_separable_cost_lower_iv(4, F(1, 10), F(1, 2))
        rhs = 4 / (iv.mpf(1) / 2) * sym_kl_boundary_iv(4, F(1, 10))
        self.assertTrue(overlap(lhs, rhs))
        with self.assertRaises(ValueError):
            product_separable_cost_lower_iv(4, F(1, 10), F(0))

    def test_constant_gap_is_four_not_one(self) -> None:
        """With the margin-class KL gap^2/(2 sigma^2) the cost ratio tends to 4."""
        for n, delta in [(10, F(1, 20)), (100, F(1, 100)), (1000, F(1, 100))]:
            r = cost_ratio_iv(n, delta, F(1), F(1))
            self.assertTrue(certified_le(iv.mpf(4), r))
            self.assertTrue(certified_le(r, iv.mpf("4.2")))
        r_big = cost_ratio_iv(10000, F(1, 10000), F(1), F(1))
        self.assertTrue(certified_le(iv.mpf(4), r_big))
        self.assertTrue(certified_le(r_big, iv.mpf("4.001")))
        # scaling: the ratio does not depend on sigma/gap
        self.assertTrue(
            overlap(
                cost_ratio_iv(10, F(1, 20), F(1), F(1)), cost_ratio_iv(10, F(1, 20), F(3), F(2))
            )
        )
        self.assertEqual(gaussian_boundary_kl(F(1), F(1)), F(1, 2))


class AssumedTailOracleTests(unittest.TestCase):
    """The union-bound step assumes a per-arm tail; for Bernoulli arms (Hoeffding, sigma = 1/2)
    the tail is checked against the exact binomial distribution."""

    def test_bernoulli_tail_below_subgaussian_bound(self) -> None:
        gap, sigma = F(1, 2), F(1, 2)  # tau = 1/2, margin gap/2 = 1/4, so p = 3/4
        p = F(3, 4)
        for n in range(1, 61):
            tail = hoeffding_bernoulli_tail_exact(n, p, n // 2)  # P(mean <= 1/2)
            bound = subgaussian_tail_bound_iv(n, gap, sigma)
            tail_iv = iv.mpf(tail.numerator) / tail.denominator
            self.assertTrue(certified_le(tail_iv, bound), n)

    def test_equal_allocation_union_bound_with_exact_tails(self) -> None:
        n_arms, delta = 5, F(1, 10)
        per_arm = equal_allocation_per_arm(n_arms, delta, F(1, 2), F(1, 2))
        n = int(per_arm.b) + 1
        total = n_arms * hoeffding_bernoulli_tail_exact(n, F(3, 4), n // 2)
        self.assertLessEqual(total, delta)

    def test_binomial_tail_validation(self) -> None:
        with self.assertRaises(ValueError):
            hoeffding_bernoulli_tail_exact(0, F(1, 2), 0)
        self.assertEqual(hoeffding_bernoulli_tail_exact(3, F(1, 2), 3), 1)
        self.assertEqual(hoeffding_bernoulli_tail_exact(3, F(1, 2), -1), 0)


if __name__ == "__main__":
    unittest.main()
