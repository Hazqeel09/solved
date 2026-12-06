"""Tests for solved.market_impact, with independent oracles (brute force, linear solve)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction as F

from solved.market_impact import (
    cournot_equilibrium,
    cournot_first_order_solution,
    kelly_binary_growth,
    kelly_growth_derivative,
    newsvendor_critical_fractile,
    newsvendor_expected_profit,
    newsvendor_optimal_order,
    twap_quadratic_cost,
)


def _random_pmf(rng: random.Random, size: int) -> list[F]:
    weights = [rng.randint(0, 6) for _ in range(size)]
    if sum(weights) == 0:
        weights[0] = 1
    total = sum(weights)
    return [F(w, total) for w in weights]


class NewsvendorTests(unittest.TestCase):
    def test_fractile_values_and_validation(self) -> None:
        self.assertEqual(newsvendor_critical_fractile(F(3), F(1)), F(3, 4))
        self.assertEqual(newsvendor_critical_fractile(F(1), F(1)), F(1, 2))
        for bad in ((F(0), F(1)), (F(1), F(0)), (F(-1), F(2))):
            with self.assertRaises(ValueError):
                newsvendor_critical_fractile(*bad)

    def test_rule_matches_brute_force_argmax(self) -> None:
        """The fractile rule attains the brute-force maximum of expected profit over q."""
        rng = random.Random(20261206)
        for _ in range(300):
            size = rng.randint(1, 7)
            pmf = _random_pmf(rng, size)
            price = F(rng.randint(1, 12))
            cost = F(rng.randint(0, 14))
            q_rule = newsvendor_optimal_order(pmf, price, cost)
            profits = [newsvendor_expected_profit(pmf, price, cost, q) for q in range(size + 3)]
            self.assertEqual(profits[q_rule], max(profits))

    def test_marginal_identity(self) -> None:
        """pi(q+1) - pi(q) = p (1 - F(q)) - c, computed from the definition of expectation."""
        rng = random.Random(7)
        for _ in range(100):
            size = rng.randint(1, 6)
            pmf = _random_pmf(rng, size)
            price, cost = F(rng.randint(1, 9)), F(rng.randint(0, 9))
            for q in range(size + 2):
                cdf = sum((w for d, w in enumerate(pmf) if d <= q), F(0))
                lhs = newsvendor_expected_profit(pmf, price, cost, q + 1) - (
                    newsvendor_expected_profit(pmf, price, cost, q)
                )
                self.assertEqual(lhs, price * (1 - cdf) - cost)

    def test_edge_cases(self) -> None:
        # Point mass at 3: order exactly 3 when price > cost.
        pmf = [F(0), F(0), F(0), F(1)]
        self.assertEqual(newsvendor_optimal_order(pmf, F(5), F(2)), 3)
        # Cost at or above price: order nothing.
        self.assertEqual(newsvendor_optimal_order(pmf, F(2), F(2)), 0)
        self.assertEqual(newsvendor_optimal_order(pmf, F(2), F(3)), 0)
        # Ratio exactly equal to a cdf value picks the smallest such q (tie in profit).
        pmf2 = [F(1, 2), F(1, 2)]
        q = newsvendor_optimal_order(pmf2, F(2), F(1))
        self.assertEqual(q, 0)
        self.assertEqual(
            newsvendor_expected_profit(pmf2, F(2), F(1), 0),
            newsvendor_expected_profit(pmf2, F(2), F(1), 1),
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            newsvendor_optimal_order([F(1, 2)], F(1), F(0))
        with self.assertRaises(ValueError):
            newsvendor_optimal_order([F(1)], F(0), F(0))
        with self.assertRaises(ValueError):
            newsvendor_expected_profit([F(1)], F(1), F(0), -1)
        with self.assertRaises(ValueError):
            newsvendor_expected_profit([], F(1), F(0), 0)


class CournotTests(unittest.TestCase):
    def test_closed_form_matches_first_order_system(self) -> None:
        rng = random.Random(11)
        for _ in range(60):
            n = rng.randint(1, 6)
            a, c = F(rng.randint(5, 40)), F(rng.randint(0, 4))
            b = F(rng.randint(1, 5), rng.randint(1, 3))
            q_star, industry, ratio = cournot_equilibrium(a, b, c, n)
            solved = cournot_first_order_solution(a, b, c, n)
            self.assertEqual(solved, [q_star] * n)
            # Industry profit from the definition (price - cost) * total quantity.
            price = a - b * n * q_star
            self.assertEqual(industry, (price - c) * n * q_star)
            monopoly = (a - c) ** 2 / (4 * b)
            self.assertEqual(ratio, monopoly / industry)
            self.assertGreaterEqual(ratio, 1)

    def test_no_profitable_deviation_on_grid(self) -> None:
        a, b, c, n = F(10), F(1), F(1), 3
        q_star, _, _ = cournot_equilibrium(a, b, c, n)

        def profit(own: F) -> F:
            return (a - b * ((n - 1) * q_star + own) - c) * own

        for k in range(-20, 41):
            dev = q_star + F(k, 10)
            if k != 0:
                self.assertLess(profit(dev), profit(q_star))

    def test_known_values(self) -> None:
        q, _, ratio = cournot_equilibrium(F(10), F(1), F(1), 2)
        self.assertEqual(q, F(3))
        self.assertEqual(ratio, F(9, 8))
        _, _, ratio1 = cournot_equilibrium(F(10), F(1), F(1), 1)
        self.assertEqual(ratio1, F(1))  # monopoly: no dissipation

    def test_validation(self) -> None:
        for bad in ((F(5), F(1), F(5), 2), (F(5), F(0), F(1), 2), (F(5), F(1), F(1), 0)):
            with self.assertRaises(ValueError):
                cournot_equilibrium(*bad)
            with self.assertRaises(ValueError):
                cournot_first_order_solution(*bad)


class TwapTests(unittest.TestCase):
    def test_decomposition_and_brute_force_minimum(self) -> None:
        """Enumerate all nonnegative integer schedules with sum Q; the minimum is the floor
        when n | Q and the cost always decomposes as floor + variance."""
        for n, total in ((1, 5), (2, 6), (3, 6), (3, 7), (4, 8)):
            best = None
            for vs in itertools.product(range(total + 1), repeat=n):
                if sum(vs) != total:
                    continue
                cost, floor, excess = twap_quadratic_cost([F(v) for v in vs])
                self.assertEqual(cost, floor + excess)
                self.assertGreaterEqual(excess, 0)
                best = cost if best is None else min(best, cost)
            if total % n == 0:
                self.assertEqual(best, F(total * total, n))
            else:
                self.assertGreater(best, F(total * total, n))

    def test_uniqueness_of_equal_split(self) -> None:
        cost, floor, excess = twap_quadratic_cost([F(2), F(2), F(2)])
        self.assertEqual((cost, floor, excess), (F(12), F(12), F(0)))
        cost, floor, excess = twap_quadratic_cost([F(1), F(2), F(3)])
        self.assertGreater(excess, 0)
        # Negative (buy/sell) volumes are allowed by the identity.
        cost, floor, excess = twap_quadratic_cost([F(-1), F(3)])
        self.assertEqual(cost, floor + excess)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            twap_quadratic_cost([])


class KellyTests(unittest.TestCase):
    def test_exact_derivative_sign_pattern(self) -> None:
        """g'(f) > 0 for f < f*, = 0 at f*, < 0 for f > f* (exact rationals)."""
        for p in (F(51, 100), F(2, 3), F(65, 100), F(99, 100)):
            f_star = 2 * p - 1
            self.assertEqual(kelly_growth_derivative(p, f_star), 0)
            for k in range(-19, 20):
                f = F(k, 20)
                if f < f_star:
                    self.assertGreater(kelly_growth_derivative(p, f), 0)
                elif f > f_star:
                    self.assertLess(kelly_growth_derivative(p, f), 0)

    def test_float_growth_sanity(self) -> None:
        """Float sanity check only (not a certificate): the Kelly stake beats a grid."""
        f_opt, g_opt = kelly_binary_growth(0.65, 0.30)
        self.assertAlmostEqual(f_opt, 0.30, places=14)
        for k in range(-99, 100):
            f = k / 100
            if abs(f - f_opt) > 1e-9:
                self.assertLess(kelly_binary_growth(0.65, f)[1], g_opt)

    def test_simulation_of_growth_rate_sanity(self) -> None:
        """Seeded Monte Carlo (float, sanity): Kelly wealth log-growth exceeds all-in-ish."""
        rng = random.Random(3)
        p, n = 0.6, 4000
        outcomes = [rng.random() < p for _ in range(n)]

        def log_wealth(f: float) -> float:
            return sum(math.log(1 + f if w else 1 - f) for w in outcomes) / n

        self.assertGreater(log_wealth(2 * p - 1), log_wealth(0.9))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            kelly_binary_growth(0.5, 0.1)
        with self.assertRaises(ValueError):
            kelly_binary_growth(0.6, 1.0)
        with self.assertRaises(ValueError):
            kelly_growth_derivative(F(1, 2), F(0))
        with self.assertRaises(ValueError):
            kelly_growth_derivative(F(3, 5), F(-1))


if __name__ == "__main__":
    unittest.main()
