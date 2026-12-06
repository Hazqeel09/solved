"""Tests: Bregman identity, Hoeffding MGF, Hedge regret, Gibbs update, curvature-greedy recurrence.

Transcendental inequalities are checked with mpmath interval arithmetic (rigorous enclosures);
the greedy statements are checked by exhaustive enumeration of greedy trajectories (all tie
choices) and of all candidate optimal sets on small coverage functions, in exact rationals.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.mirror_descent import (
    best_subsets,
    bregman_divergence,
    coverage_function,
    curvature_greedy_ratios,
    greedy_trajectories,
    kl_mirror_update,
    total_curvature,
)
from solved.mpmath_scope import iv_workdps

F = Fraction


def _iv(x: Fraction):
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def _hedge_iv(losses: list[list[Fraction]], eta: Fraction):
    """Hedge run with interval arithmetic; returns (algorithm loss, best expert loss) enclosures."""
    k = len(losses[0])
    cum = [iv.mpf(0)] * k
    alg = iv.mpf(0)
    for row in losses:
        w = [iv.exp(-_iv(eta) * c) for c in cum]
        z = sum(w, iv.mpf(0))
        alg += sum((wi / z * _iv(li) for wi, li in zip(w, row, strict=True)), iv.mpf(0))
        cum = [c + _iv(li) for c, li in zip(cum, row, strict=True)]
    return alg, min(cum, key=lambda c: c.a)


class BregmanAndGibbsTests(unittest.TestCase):
    def test_three_point_identity_exact(self) -> None:
        def psi(v):  # negative entropy-like polynomial potential, not just a quadratic
            return sum(a**4 + a * a for a in v)

        def grad(v):
            return [4 * a**3 + 2 * a for a in v]

        rng = random.Random(1)
        for _ in range(25):
            x, y, z = ([F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(3)] for _ in "abc")
            lhs = (
                bregman_divergence(psi, grad, x, y)
                + bregman_divergence(psi, grad, y, z)
                - bregman_divergence(psi, grad, x, z)
            )
            rhs = sum(
                (gz - gy) * (xi - yi) for gz, gy, xi, yi in zip(grad(z), grad(y), x, y, strict=True)
            )
            self.assertEqual(lhs, rhs)

    @iv_workdps(40)
    def test_gibbs_update_excess_is_kl_interval(self) -> None:
        prior = [F(1, 5), F(1, 2), F(3, 10)]
        grad = [F(4, 5), F(-2, 5), F(1, 5)]
        eta = F(3, 2)
        p_star, min_obj = kl_mirror_update([float(q) for q in prior], [float(g) for g in grad], 1.5)
        self.assertAlmostEqual(sum(p_star), 1.0, places=12)  # non-certificate sanity check
        # rigorous: objective(p) - objective(p*) = (1/eta) KL(p || p*) >= 0 for sample p
        z = sum(
            (_iv(q) * iv.exp(-_iv(eta) * _iv(g)) for q, g in zip(prior, grad, strict=True)),
            iv.mpf(0),
        )
        ps = [_iv(q) * iv.exp(-_iv(eta) * _iv(g)) / z for q, g in zip(prior, grad, strict=True)]
        for p in ([F(3, 10), F(2, 5), F(3, 10)], [F(1, 10), F(4, 5), F(1, 10)]):
            obj = sum((_iv(pi) * _iv(g) for pi, g in zip(p, grad, strict=True)), iv.mpf(0)) + (
                1 / _iv(eta)
            ) * sum(
                (_iv(pi) * iv.log(_iv(pi) / _iv(q)) for pi, q in zip(p, prior, strict=True)),
                iv.mpf(0),
            )
            opt = -(1 / _iv(eta)) * iv.log(z)
            kl = (1 / _iv(eta)) * sum(
                (_iv(pi) * iv.log(_iv(pi) / s) for pi, s in zip(p, ps, strict=True)), iv.mpf(0)
            )
            diff = obj - opt - kl
            self.assertTrue(abs(diff).b < 1e-30)
            self.assertTrue(kl.a >= 0)
        self.assertAlmostEqual(min_obj, float(opt.mid), places=9)


class HoeffdingAndHedgeTests(unittest.TestCase):
    @iv_workdps(40)
    def test_hoeffding_log_mgf_interval(self) -> None:
        rng = random.Random(2)
        for _ in range(30):
            n = rng.randint(1, 5)
            raw = [rng.randint(1, 6) for _ in range(n)]
            probs = [F(r, sum(raw)) for r in raw]
            vals = [F(rng.randint(0, 10), 10) for _ in range(n)]
            mu = sum((p * v for p, v in zip(probs, vals, strict=True)), F(0))
            for s in (F(-6), F(-1, 2), F(0), F(1, 3), F(3), F(8)):
                mgf = sum(
                    (
                        _iv(p) * iv.exp(_iv(s) * _iv(v - mu))
                        for p, v in zip(probs, vals, strict=True)
                    ),
                    iv.mpf(0),
                )
                self.assertTrue(iv.log(mgf).b <= (_iv(s) ** 2 / 8).a + iv.mpf(10) ** -30)

    @iv_workdps(40)
    def test_hoeffding_two_point_extremal_distribution_is_close_to_bound(self) -> None:
        # Bernoulli(1/2) with s = 2: log mgf = log cosh(1) vs s^2/8 = 1/2 (bound slack, not tight)
        mgf = (iv.exp(iv.mpf(1)) + iv.exp(iv.mpf(-1))) / 2
        self.assertTrue(iv.log(mgf).b < 0.5)

    @iv_workdps(40)
    def test_hedge_regret_below_bound_rigorously(self) -> None:
        rng = random.Random(3)
        for _ in range(12):
            k = rng.randint(2, 4)
            t = rng.randint(1, 8)
            losses = [[F(rng.randint(0, 10), 10) for _ in range(k)] for _ in range(t)]
            for eta in (F(1, 10), F(1, 2), F(2), F(5)):
                alg, best = _hedge_iv(losses, eta)
                bound = iv.log(iv.mpf(k)) / _iv(eta) + _iv(eta) * t / 8
                self.assertTrue((alg - best).b <= bound.a)

    @iv_workdps(40)
    def test_hedge_single_expert_and_zero_losses(self) -> None:
        alg, best = _hedge_iv([[F(1, 2)], [F(1, 3)]], F(1))
        self.assertTrue(abs(alg - best).b < 1e-30)  # one expert: regret exactly 0 (ln 1 = 0)
        alg, best = _hedge_iv([[F(0), F(0)]] * 3, F(1))
        self.assertTrue(abs(alg).b < 1e-30)


class CurvatureGreedyTests(unittest.TestCase):
    def _random_coverage(self, rng: random.Random, ground: int, items: int):
        covers = [frozenset(u for u in range(items) if rng.random() < 0.4) for _ in range(ground)]
        weights = {u: F(rng.randint(1, 5)) for u in range(items)}
        return coverage_function(covers, weights), covers, weights

    def test_recurrence_and_bound_with_disjoint_optimum(self) -> None:
        # Lean theorem greedy_curvature_bound: O disjoint from the prefixes G_t, t < k
        rng = random.Random(10)
        checked = 0
        for _ in range(40):
            ground, k = rng.randint(4, 7), rng.randint(1, 3)
            f, _, _ = self._random_coverage(rng, ground, 6)
            c = total_curvature(f, ground)
            if c == 0 or c > 1:
                continue
            for traj in greedy_trajectories(f, ground, k):
                prefixes = traj[:k]
                for opt in best_subsets(f, ground, k):
                    if any(opt & g for g in prefixes):
                        continue
                    for t in range(k):
                        self.assertGreaterEqual(
                            f(traj[t + 1]) - f(traj[t]), (f(opt) - c * f(traj[t])) / k
                        )
                    ratio = (1 - (1 - c / k) ** k) / c
                    self.assertGreaterEqual(f(traj[k]), ratio * f(opt))
                    checked += 1
        self.assertGreater(checked, 200)

    def test_overlapping_optimum_is_not_covered_by_the_recurrence(self) -> None:
        # f modular: Curv f c holds for every c in (0, 1]. Items 3, 2, 1, k = 2, c = 1/10: greedy
        # picks 3 then 2 = OPT = 5, but the recurrence needs g(2) - g(1) >= (5 - 3/10)/2 = 2.35
        # while it is 2: the recurrence needs O disjoint from the greedy prefixes.
        covers = [frozenset({0}), frozenset({1}), frozenset({2})]
        weights = {0: F(3), 1: F(2), 2: F(1)}
        f = coverage_function(covers, weights)
        traj = greedy_trajectories(f, 3, 2)[0]
        opt = frozenset({0, 1})
        self.assertEqual(f(traj[2]), f(opt))
        c = F(1, 10)
        self.assertLess(f(traj[2]) - f(traj[1]), (f(opt) - c * f(traj[1])) / 2)

    def test_search_for_counterexamples_to_the_bound_with_arbitrary_optimum(self) -> None:
        # empirical only (not covered by the Lean theorem): all optimal sets, all tie choices
        rng = random.Random(77)
        for _ in range(60):
            ground, k = rng.randint(4, 7), rng.randint(1, 4)
            f, _, _ = self._random_coverage(rng, ground, 7)
            c = total_curvature(f, ground)
            if c == 0 or c > 1:
                continue
            ratio = (1 - (1 - c / k) ** k) / c
            opt_val = max(f(o) for o in best_subsets(f, ground, k))
            for traj in greedy_trajectories(f, ground, k):
                self.assertGreaterEqual(f(traj[k]), ratio * opt_val)

    def test_curvature_values(self) -> None:
        disjoint = coverage_function([frozenset({0}), frozenset({1})], {0: F(1), 1: F(1)})
        self.assertEqual(total_curvature(disjoint, 2), 0)
        same = coverage_function([frozenset({0}), frozenset({0})], {0: F(1)})
        self.assertEqual(total_curvature(same, 2), 1)

    def test_ratio_function(self) -> None:
        fin, cont = curvature_greedy_ratios(1, F(1))
        self.assertEqual(fin, 1)
        self.assertGreater(cont, 0.63)
        fin5, cont5 = curvature_greedy_ratios(5, F(1))
        self.assertEqual(fin5, 1 - F(4, 5) ** 5)
        self.assertGreaterEqual(float(fin5), cont5)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            curvature_greedy_ratios(0, F(1, 2))
        with self.assertRaises(ValueError):
            curvature_greedy_ratios(3, F(0))
        with self.assertRaises(ValueError):
            coverage_function([frozenset({1})], {0: F(1)})
        with self.assertRaises(ValueError):
            greedy_trajectories(lambda s: F(0), 2, 3)


if __name__ == "__main__":
    unittest.main()
