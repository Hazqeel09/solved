"""Tests for blending, shake-up variance, sub-Gaussian selection bias, leakage and update counts."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.leaderboard_fit import (
    blend_variance,
    ladder_max_updates,
    oof_leakage_bias,
    optimal_cv_pub_blend,
    public_private_shakeup_variance,
    rademacher_max_expectation,
    subgaussian_max_ceiling,
)
from solved.mpmath_scope import iv_workprec


def _mean_variance_enum(n: int, weight: Fraction) -> tuple[Fraction, Fraction]:
    """Mean/variance of weight * (mean of n fair +-1 draws), by enumerating all 2^n outcomes."""
    values = [weight * Fraction(sum(o), n) for o in itertools.product((-1, 1), repeat=n)]
    mean = sum(values) / len(values)
    return mean, sum((v - mean) ** 2 for v in values) / len(values)


def _blend_variance_enum(n_cv: int, n_pub: int, w: Fraction) -> Fraction:
    """Var(w A + (1-w) B), A, B means of independent +-1 samples (sigma2 = 1), by enumeration."""
    outs = [
        w * Fraction(sum(a), n_cv) + (1 - w) * Fraction(sum(b), n_pub)
        for a in itertools.product((-1, 1), repeat=n_cv)
        for b in itertools.product((-1, 1), repeat=n_pub)
    ]
    mean = sum(outs) / len(outs)
    return sum((v - mean) ** 2 for v in outs) / len(outs)


class LeaderboardFitTests(unittest.TestCase):
    def test_blend_variance_by_enumeration_and_minimiser(self) -> None:
        for n_cv, n_pub in ((1, 1), (2, 3), (4, 2), (3, 5)):
            for w in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(5, 4)):
                self.assertEqual(
                    _blend_variance_enum(n_cv, n_pub, w),
                    blend_variance(Fraction(1), Fraction(n_cv), Fraction(n_pub), w),
                )
            w_star, v_star = optimal_cv_pub_blend(Fraction(1), Fraction(n_cv), Fraction(n_pub))
            self.assertEqual(_blend_variance_enum(n_cv, n_pub, w_star), v_star)
            # strict minimiser: every other weight on a fine rational grid is strictly worse
            for k in range(-20, 41):
                w = Fraction(k, 20)
                if w != w_star:
                    self.assertGreater(
                        blend_variance(Fraction(1), Fraction(n_cv), Fraction(n_pub), w), v_star
                    )
            self.assertLess(v_star, Fraction(1, n_cv))
            self.assertLess(v_star, Fraction(1, n_pub))
        self.assertEqual(_mean_variance_enum(4, Fraction(1))[1], Fraction(1, 4))

    def test_shakeup_variance_by_enumeration_and_equality_case(self) -> None:
        for n_pub, n_priv in ((1, 1), (2, 2), (1, 3), (3, 2)):
            diffs = [
                Fraction(sum(a), n_pub) - Fraction(sum(b), n_priv)
                for a in itertools.product((-1, 1), repeat=n_pub)
                for b in itertools.product((-1, 1), repeat=n_priv)
            ]
            mean = sum(diffs) / len(diffs)
            var = sum((d - mean) ** 2 for d in diffs) / len(diffs)
            v, floor = public_private_shakeup_variance(
                Fraction(1), Fraction(n_pub), Fraction(n_priv)
            )
            self.assertEqual(var, v)
            self.assertGreaterEqual(v, floor)
            self.assertEqual(v == floor, n_pub == n_priv)  # equality exactly at equal split
        # fixed total N = 12: the equal split is the strict minimiser over integer splits
        best = min(range(1, 12), key=lambda a: Fraction(1, a) + Fraction(1, 12 - a))
        self.assertEqual(best, 6)

    @iv_workprec(80)
    def test_subgaussian_max_against_exact_rademacher_expectation(self) -> None:
        for m in range(1, 11):  # brute force the expectation of the max over all 2^m sign vectors
            total = sum(max(o) for o in itertools.product((-1, 1), repeat=m))
            self.assertEqual(Fraction(total, 2**m), rademacher_max_expectation(Fraction(1), m))
        for m in (1, 2, 3, 10, 100, 10**4):
            exact = rademacher_max_expectation(Fraction(1), m)
            bound = (2 * iv.log(m)) ** 0.5 if m > 1 else iv.mpf(0)
            e = iv.mpf(exact.numerator) / iv.mpf(exact.denominator)
            self.assertLessEqual(e.b, bound.a if m > 1 else 0)  # E max <= sqrt(2 ln M)
        # M = 1 is the equality case of the bound: both sides are 0.
        self.assertEqual(rademacher_max_expectation(Fraction(1), 1), 0)
        self.assertEqual(subgaussian_max_ceiling(1.0, 100.0, 1.0), 0.0)
        # scaling: variance proxy sigma^2/n gives sigma/sqrt(n) * sqrt(2 ln M)
        self.assertAlmostEqual(
            subgaussian_max_ceiling(2.0, 400.0, 50.0), 2.0 / 20.0 * math.sqrt(2 * math.log(50)), 12
        )
        # monotone in M (float sanity check)
        values = [subgaussian_max_ceiling(1.0, 1000.0, float(m)) for m in (1, 2, 10, 1000)]
        self.assertEqual(values, sorted(values))

    @iv_workprec(100)
    def test_threshold_equivalence(self) -> None:
        # sigma sqrt(2 ln M / n) < eps  <=>  M < exp(n eps^2 / (2 sigma^2)), integer M, rational data
        rng = random.Random(7)
        for _ in range(60):
            sigma = Fraction(rng.randint(1, 8), 4)
            n = Fraction(rng.randint(10, 400))
            eps = Fraction(rng.randint(1, 30), 100)
            thr = iv.exp(
                iv.mpf(n.numerator)
                * (eps * eps).numerator
                / (eps * eps).denominator
                / (2 * iv.mpf(sigma.numerator) ** 2 / sigma.denominator**2)
            )
            m_max = int(thr.a) if thr.a < 10**6 else 10**6
            for m in {1, max(1, m_max - 1), m_max, m_max + 1, m_max + 2}:
                if m > 10**6:
                    continue
                lhs = float(sigma) * math.sqrt(2 * math.log(m) / float(n)) < float(eps)
                if thr.a < m < thr.b or abs(m - float(thr.a)) < 1e-9:
                    continue  # too close to the threshold for a float comparison
                self.assertEqual(lhs, m < thr.a, (sigma, n, eps, m))

    def test_leakage_by_explicit_average(self) -> None:
        rho, l_true, l_leak = Fraction(1, 4), Fraction(3, 5), Fraction(1, 10)
        rows = [l_leak] * 3 + [l_true] * 9  # 12 rows, 3 leaked: rho = 1/4
        reported = sum(rows) / len(rows)
        self.assertEqual(l_true - reported, oof_leakage_bias(rho, l_true, l_leak))
        self.assertEqual(oof_leakage_bias(Fraction(1), Fraction(1), Fraction(0)), 1)
        self.assertGreater(oof_leakage_bias(Fraction(1, 1000), Fraction(1), Fraction(0)), 0)

    def test_update_count_is_attained_and_unbeatable(self) -> None:
        for bound, eta in (
            (Fraction(1), Fraction(1, 100)),
            (Fraction(1), Fraction(3, 10)),
            (Fraction(0), Fraction(1, 2)),
            (Fraction(1, 3), Fraction(1, 3)),
        ):
            k = ladder_max_updates(bound, eta)
            # attained: scores B, B - eta, ..., B - k eta stay in [0, B]
            scores = [bound - j * eta for j in range(k + 1)]
            self.assertTrue(all(0 <= s <= bound for s in scores))
            # k + 1 updates would leave [0, B]
            self.assertLess(bound - (k + 1) * eta, 0)
        self.assertEqual(ladder_max_updates(Fraction(1), Fraction(1, 100)), 100)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            optimal_cv_pub_blend(Fraction(0), Fraction(10), Fraction(10))
        with self.assertRaises(ValueError):
            blend_variance(Fraction(1), Fraction(0), Fraction(1), Fraction(1, 2))
        with self.assertRaises(ValueError):
            public_private_shakeup_variance(Fraction(1), Fraction(0), Fraction(10))
        with self.assertRaises(ValueError):
            subgaussian_max_ceiling(1.0, 100.0, 0.5)
        with self.assertRaises(ValueError):
            rademacher_max_expectation(Fraction(1), 0)
        with self.assertRaises(ValueError):
            oof_leakage_bias(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            ladder_max_updates(Fraction(1), Fraction(0))


if __name__ == "__main__":
    unittest.main()
