"""Tests for results/correlated-portfolio-bounds and solved/portfolio_bounds.py."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.portfolio_bounds import (
    binomial_moments,
    chung_erdos_lower,
    dawson_sankoff_lower,
    exchangeable_asymptotic_floor,
    exchangeable_latent_hit_prob,
    exchangeable_lower_witness,
    exchangeable_portfolio_lower,
    exchangeable_portfolio_upper,
    exchangeable_upper_witness,
    greedy_hit_portfolio,
    hunter_worsley_chain_upper,
    independent_portfolio_hit,
    portfolio_hit_probability,
    submodular_online_upper_bound,
)


def _moments(dist: list[tuple[Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
    mean = sum((w * q for w, q in dist), Fraction(0))
    var = sum((w * (q - mean) ** 2 for w, q in dist), Fraction(0))
    return mean, var


class CorrelatedPortfolioBoundsTests(unittest.TestCase):
    def test_exchangeable_witnesses_attain_exact_bounds_all_k(self) -> None:
        params = [
            (Fraction(1, 10), Fraction(0)),
            (Fraction(1, 5), Fraction(1, 10)),
            (Fraction(1, 5), Fraction(1, 4)),
            (Fraction(1, 5), Fraction(1, 2)),
            (Fraction(1, 2), Fraction(3, 4)),
            (Fraction(4, 5), Fraction(1)),
        ]
        for p, rho in params:
            up_w = list(exchangeable_upper_witness(p, rho))
            lo_w = list(exchangeable_lower_witness(p, rho))
            for w_dist in (up_w, lo_w):
                self.assertEqual(sum((w for w, _ in w_dist), Fraction(0)), Fraction(1))
                self.assertTrue(all(w >= 0 and Fraction(0) <= q <= Fraction(1) for w, q in w_dist))
                mean, var = _moments(w_dist)
                self.assertEqual(mean, p)
                self.assertEqual(var, rho * p * (1 - p))
            for k in (1, 2, 3, 5, 10, 20):
                self.assertEqual(
                    exchangeable_latent_hit_prob(up_w, k),
                    exchangeable_portfolio_upper(p, rho, k),
                )
                self.assertEqual(
                    exchangeable_latent_hit_prob(lo_w, k),
                    exchangeable_portfolio_lower(p, rho, k),
                )
                self.assertLessEqual(
                    exchangeable_portfolio_lower(p, rho, k),
                    exchangeable_portfolio_upper(p, rho, k),
                )
                self.assertLessEqual(
                    exchangeable_portfolio_upper(p, rho, k),
                    independent_portfolio_hit(p, k),
                )
                if rho > 0 and k >= 2:
                    self.assertLess(
                        exchangeable_portfolio_upper(p, rho, k),
                        independent_portfolio_hit(p, k),
                    )

    def test_exchangeable_boundary_regimes(self) -> None:
        for p in (Fraction(1, 10), Fraction(1, 3), Fraction(7, 10)):
            for k in (1, 2, 5, 12):
                ind = independent_portfolio_hit(p, k)
                self.assertEqual(exchangeable_portfolio_lower(p, 0, k), ind)
                self.assertEqual(exchangeable_portfolio_upper(p, 0, k), ind)
                self.assertEqual(exchangeable_portfolio_lower(p, 1, k), p)
                self.assertEqual(exchangeable_portfolio_upper(p, 1, k), p)
                self.assertEqual(exchangeable_portfolio_lower(p, Fraction(1, 3), 1), p)
                self.assertEqual(exchangeable_portfolio_upper(p, Fraction(1, 3), 1), p)

    def test_random_latent_distributions_obey_exact_envelope(self) -> None:
        rng = random.Random(20261129)
        for _ in range(150):
            n_atoms = rng.randint(2, 7)
            raw_w = [rng.randint(1, 20) for _ in range(n_atoms)]
            total_w = sum(raw_w)
            weights = [Fraction(w, total_w) for w in raw_w]
            qs = [Fraction(rng.randint(0, 20), 20) for _ in range(n_atoms)]
            dist = list(zip(weights, qs))
            p, var = _moments(dist)
            if not (Fraction(0) < p < Fraction(1)):
                continue
            rho = var / (p * (1 - p))
            self.assertTrue(Fraction(0) <= rho <= Fraction(1))
            for k in (1, 2, 3, 4, 7, 15):
                actual = exchangeable_latent_hit_prob(dist, k)
                lo = exchangeable_portfolio_lower(p, rho, k)
                up = exchangeable_portfolio_upper(p, rho, k)
                self.assertTrue(lo <= actual <= up)
                s1 = k * p
                two_s2 = k * (k - 1) * (p * p + var)
                self.assertLessEqual(dawson_sankoff_lower(s1, two_s2), actual)
                self.assertLessEqual(chung_erdos_lower(s1, two_s2), actual)
                self.assertLessEqual(
                    chung_erdos_lower(s1, two_s2), dawson_sankoff_lower(s1, two_s2)
                )

    def test_asymptotic_floor_strict_ceiling_for_lower_envelope(self) -> None:
        for p in (Fraction(1, 10), Fraction(1, 5), Fraction(1, 2)):
            for rho in (Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
                floor_inf = exchangeable_asymptotic_floor(p, rho)
                self.assertLess(floor_inf, Fraction(1))
                prev = Fraction(0)
                for k in (1, 2, 5, 10, 50):
                    lo = exchangeable_portfolio_lower(p, rho, k)
                    self.assertTrue(prev < lo < floor_inf)
                    prev = lo

    def test_discrete_union_bounds_and_greedy_certificates_exhaustive(self) -> None:
        rng = random.Random(42)
        for _ in range(60):
            n_states = 8
            raw_mu = [rng.randint(0, 10) for _ in range(n_states)]
            if sum(raw_mu) == 0:
                raw_mu[0] = 1
            mu = {w: Fraction(v, sum(raw_mu)) for w, v in enumerate(raw_mu)}
            n_items = 6
            events = {
                i: {w for w in range(n_states) if rng.random() < 0.35} for i in range(n_items)
            }
            items = list(range(n_items))

            for r in range(1, n_items + 1):
                for subset in itertools.combinations(items, r):
                    actual = portfolio_hit_probability(mu, events, subset)
                    s1, two_s2 = binomial_moments(mu, events, subset)
                    self.assertLessEqual(chung_erdos_lower(s1, two_s2), actual)
                    self.assertLessEqual(dawson_sankoff_lower(s1, two_s2), actual)
                    for m in (1, 2, 3, 5):
                        self.assertLessEqual(dawson_sankoff_lower(s1, two_s2, m=m), actual)
                    self.assertLessEqual(actual, hunter_worsley_chain_upper(mu, events, subset))

            for k in (1, 2, 3, 4):
                opt = max(
                    portfolio_hit_probability(mu, events, sub)
                    for sub in itertools.combinations(items, k)
                )
                selected, greedy_val, online_ub = greedy_hit_portfolio(mu, events, items, k)
                self.assertEqual(len(selected), k)
                self.assertEqual(greedy_val, portfolio_hit_probability(mu, events, selected))
                self.assertTrue(greedy_val <= opt <= online_ub)
                self.assertGreaterEqual(
                    float(greedy_val), (1.0 - (1.0 - 1.0 / k) ** k) * float(opt) - 1e-12
                )
                self.assertGreaterEqual(
                    float(greedy_val), (1.0 - math.exp(-1.0)) * float(opt) - 1e-12
                )
                arbitrary_ub = submodular_online_upper_bound(mu, events, selected[:1], items, k)
                self.assertLessEqual(opt, arbitrary_ub)

    def test_proof_worked_table_values(self) -> None:
        p = Fraction(1, 5)
        self.assertEqual(round(float(exchangeable_asymptotic_floor(p, Fraction(1, 4))), 4), 0.5000)
        self.assertEqual(
            round(float(exchangeable_portfolio_lower(p, Fraction(1, 4), 10)), 4), 0.4970
        )
        self.assertEqual(
            round(float(exchangeable_portfolio_upper(p, Fraction(1, 4), 10)), 4), 0.8147
        )
        self.assertEqual(round(float(independent_portfolio_hit(p, 10)), 4), 0.8926)
        self.assertEqual(
            round(float(exchangeable_portfolio_upper(p, Fraction(1, 2), 10)), 4), 0.6901
        )
        self.assertEqual(round(float(exchangeable_asymptotic_floor(p, Fraction(1, 2))), 4), 0.3333)

    def test_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            exchangeable_portfolio_upper(0, Fraction(1, 2), 3)
        with self.assertRaises(ValueError):
            exchangeable_portfolio_lower(Fraction(1, 2), Fraction(3, 2), 3)
        with self.assertRaises(ValueError):
            exchangeable_portfolio_upper(Fraction(1, 2), Fraction(1, 4), 0)
        with self.assertRaises(ValueError):
            dawson_sankoff_lower(Fraction(1, 2), Fraction(1, 4), m=0)
        with self.assertRaises(ValueError):
            exchangeable_latent_hit_prob([(Fraction(1, 2), Fraction(1, 2))], 2)


if __name__ == "__main__":
    unittest.main()
