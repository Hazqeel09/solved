"""Tests for results/correlated-portfolio-bounds and solved/portfolio_bounds.py."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.portfolio_bounds import (
    binomial_moments,
    chain_union_upper,
    chung_erdos_lower,
    dawson_sankoff_extremal_counts,
    dawson_sankoff_lower,
    exchangeable_asymptotic_floor,
    exchangeable_latent_hit_prob,
    exchangeable_lower_witness,
    exchangeable_portfolio_lower,
    exchangeable_portfolio_upper,
    exchangeable_upper_witness,
    greedy_hit_portfolio,
    hunter_worsley_tree_upper,
    independent_portfolio_hit,
    portfolio_hit_probability,
    submodular_online_upper_bound,
)


def _r4(x: Fraction) -> float:
    """Exact rounding of a rational to four decimals (no float arithmetic on the value)."""
    return float(Fraction(round(x * 10000), 10000))


def _prufer_trees(n: int):
    """All labelled trees on ``n`` vertices (independent oracle, Prufer decoding)."""
    if n == 1:
        yield []
        return
    if n == 2:
        yield [(0, 1)]
        return
    for seq in itertools.product(range(n), repeat=n - 2):
        degree = [1] * n
        for v in seq:
            degree[v] += 1
        edges = []
        for v in seq:
            leaf = min(u for u in range(n) if degree[u] == 1)
            edges.append((min(leaf, v), max(leaf, v)))
            degree[leaf] -= 1
            degree[v] -= 1
        u, w = [x for x in range(n) if degree[x] == 1]
        edges.append((u, w))
        yield edges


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
                    self.assertLessEqual(actual, chain_union_upper(mu, events, subset))

            for k in (1, 2, 3, 4):
                opt = max(
                    portfolio_hit_probability(mu, events, sub)
                    for sub in itertools.combinations(items, k)
                )
                selected, greedy_val, online_ub = greedy_hit_portfolio(mu, events, items, k)
                self.assertEqual(len(selected), k)
                self.assertEqual(greedy_val, portfolio_hit_probability(mu, events, selected))
                self.assertTrue(greedy_val <= opt <= online_ub)
                # exact rational check of the (1 - (1 - 1/k)^k) guarantee
                self.assertGreaterEqual(greedy_val, (1 - (1 - Fraction(1, k)) ** k) * opt)
                # interval-certified (1 - 1/e) guarantee
                bound = (1 - iv.exp(-1)) * iv.mpf(opt.numerator) / opt.denominator
                self.assertLessEqual(
                    bound.b, (iv.mpf(greedy_val.numerator) / greedy_val.denominator).a
                )
                arbitrary_ub = submodular_online_upper_bound(mu, events, selected[:1], items, k)
                self.assertLessEqual(opt, arbitrary_ub)

    def test_proof_worked_table_values(self) -> None:
        p = Fraction(1, 5)
        self.assertEqual(_r4(exchangeable_asymptotic_floor(p, Fraction(1, 4))), 0.5)
        self.assertEqual(_r4(exchangeable_portfolio_lower(p, Fraction(1, 4), 10)), 0.4970)
        self.assertEqual(_r4(exchangeable_portfolio_upper(p, Fraction(1, 4), 10)), 0.8147)
        self.assertEqual(_r4(independent_portfolio_hit(p, 10)), 0.8926)
        self.assertEqual(_r4(exchangeable_portfolio_upper(p, Fraction(1, 2), 10)), 0.6901)
        self.assertEqual(_r4(exchangeable_asymptotic_floor(p, Fraction(1, 2))), 0.3333)

    def test_hunter_worsley_tree_all_trees_oracle(self) -> None:
        """Every spanning tree bounds the union; Kruskal attains the minimum over all trees."""
        rng = random.Random(7)
        for _ in range(40):
            n_states = 7
            raw = [rng.randint(0, 6) for _ in range(n_states)]
            if sum(raw) == 0:
                raw[0] = 1
            mu = {w: Fraction(v, sum(raw)) for w, v in enumerate(raw)}
            n = rng.randint(1, 5)
            events = {i: {w for w in range(n_states) if rng.random() < 0.45} for i in range(n)}
            sel = list(range(n))
            actual = portfolio_hit_probability(mu, events, sel)
            bounds = [hunter_worsley_tree_upper(mu, events, sel, tr) for tr in _prufer_trees(n)]
            self.assertEqual(len(bounds), n ** (n - 2) if n > 2 else 1)  # Cayley's formula
            self.assertTrue(all(actual <= b for b in bounds))
            best = hunter_worsley_tree_upper(mu, events, sel)
            self.assertEqual(best, min(bounds))
            if n >= 2:
                self.assertLessEqual(best, chain_union_upper(mu, events, sel))

    def test_hunter_worsley_tight_and_slack(self) -> None:
        # Tight: pairwise-only overlaps along a tree (union of three sets, chain structure).
        mu = {w: Fraction(1, 4) for w in range(4)}
        ev = {0: {0, 1}, 1: {1, 2}, 2: {2, 3}}
        self.assertEqual(portfolio_hit_probability(mu, ev, [0, 1, 2]), Fraction(1))
        self.assertEqual(hunter_worsley_tree_upper(mu, ev, [0, 1, 2]), Fraction(1))
        # Slack: a point in all three sets is over-subtracted by pairs, union strictly below.
        ev2 = {0: {0}, 1: {0}, 2: {0}}
        self.assertEqual(hunter_worsley_tree_upper(mu, ev2, [0, 1, 2]), Fraction(1, 4))
        ev3 = {0: {0, 1}, 1: {0, 2}, 2: {1, 2}}
        self.assertLess(portfolio_hit_probability(mu, ev3, [0, 1, 2]), Fraction(1))
        self.assertEqual(hunter_worsley_tree_upper(mu, ev3, [0, 1, 2]), Fraction(1))
        self.assertEqual(hunter_worsley_tree_upper(mu, ev3, []), Fraction(0))
        with self.assertRaises(ValueError):
            hunter_worsley_tree_upper(mu, ev3, [0, 1, 2], [(0, 1)])
        with self.assertRaises(ValueError):
            hunter_worsley_tree_upper(mu, ev3, [0, 1, 2], [(0, 1), (0, 1)])

    def test_dawson_sankoff_optimal_m_brute_force(self) -> None:
        rng = random.Random(11)
        for _ in range(300):
            s1 = Fraction(rng.randint(1, 40), rng.randint(1, 8))
            t = Fraction(rng.randint(0, 200), rng.randint(1, 8))
            best = max(dawson_sankoff_lower(s1, t, m=m) for m in range(1, int(t // s1) + 60))
            self.assertEqual(dawson_sankoff_lower(s1, t), best)
        # tie when two_S2 / S1 is an integer
        s1, t = Fraction(2), Fraction(6)
        self.assertEqual(dawson_sankoff_lower(s1, t, m=3), dawson_sankoff_lower(s1, t, m=4))
        self.assertEqual(dawson_sankoff_lower(0, 5), Fraction(0))

    def test_dawson_sankoff_attained_by_extremal_hit_counts(self) -> None:
        """Build real events whose hit-count law is the extremal one; the bound is then equal."""
        for s1, t in [
            (Fraction(1, 2), Fraction(1, 4)),
            (Fraction(3, 10), Fraction(3, 5)),
            (Fraction(1, 2), Fraction(1, 2)),
            (Fraction(2, 5), Fraction(0)),
        ]:
            m, a, b = dawson_sankoff_extremal_counts(s1, t)
            n = m + 1
            # states: 0 -> in no event, 1 -> in events 0..m-1, 2 -> in events 0..m
            mu = {0: 1 - a - b, 1: a, 2: b}
            ev = {i: set() for i in range(n)}
            for i in range(m):
                ev[i].add(1)
            for i in range(m + 1):
                ev[i].add(2)
            sel = list(range(n))
            got_s1, got_t = binomial_moments(mu, ev, sel)
            self.assertEqual((got_s1, got_t), (s1, t))
            self.assertEqual(portfolio_hit_probability(mu, ev, sel), a + b)
            self.assertEqual(dawson_sankoff_lower(s1, t), a + b)
        with self.assertRaises(ValueError):
            dawson_sankoff_extremal_counts(0, 1)
        with self.assertRaises(ValueError):
            dawson_sankoff_extremal_counts(Fraction(5), Fraction(0))

    def test_exchangeable_envelope_against_explicit_events(self) -> None:
        """First-principles oracle: enumerate the latent atom x {0,1}^k outcome space."""
        dists = [
            [(Fraction(1, 2), Fraction(1, 4)), (Fraction(1, 2), Fraction(3, 4))],
            [
                (Fraction(1, 3), Fraction(0)),
                (Fraction(1, 3), Fraction(1, 2)),
                (Fraction(1, 3), Fraction(1)),
            ],
        ]
        for dist in dists:
            p, var = _moments(dist)
            rho = var / (p * (1 - p))
            for k in range(1, 6):
                mu: dict[tuple[int, tuple[int, ...]], Fraction] = {}
                for ai, (w, q) in enumerate(dist):
                    for outc in itertools.product((0, 1), repeat=k):
                        pr = w
                        for x in outc:
                            pr *= q if x else 1 - q
                        mu[(ai, outc)] = pr
                ev = {i: {om for om in mu if om[1][i] == 1} for i in range(k)}
                sel = list(range(k))
                actual = portfolio_hit_probability(mu, ev, sel)
                self.assertEqual(actual, exchangeable_latent_hit_prob(dist, k))
                self.assertLessEqual(exchangeable_portfolio_lower(p, rho, k), actual)
                self.assertLessEqual(actual, exchangeable_portfolio_upper(p, rho, k))
                s1, t = binomial_moments(mu, ev, sel)
                self.assertEqual(s1, k * p)
                self.assertEqual(t, k * (k - 1) * (p * p + var))
                self.assertLessEqual(dawson_sankoff_lower(s1, t), actual)
                self.assertLessEqual(actual, hunter_worsley_tree_upper(mu, ev, sel))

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
        with self.assertRaises(ValueError):
            portfolio_hit_probability({0: Fraction(-1)}, {0: {0}}, [0])
        with self.assertRaises(ValueError):
            exchangeable_portfolio_upper(Fraction(1, 2), Fraction(-1, 4), 3)


if __name__ == "__main__":
    unittest.main()
