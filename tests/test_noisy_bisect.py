"""Tests for solved.noisy_bisect.

Independent oracles: dynamic programming over all query splits (search), exhaustive enumeration
of every outcome history of the i.i.d. finite space (martingale, type-I error, power,
expected log wealth) and exact enumeration of the familywise error of e-variable families.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.noisy_bisect import (
    bisect_queries_needed,
    bonferroni_e_threshold,
    chebyshev_failure_bound,
    expected_log_wealth_interval,
    expected_wealth,
    familywise_error,
    growth_rate_lower_bound,
    law_mean,
    log_wealth_gap,
    min_samples_expected_log,
    min_worst_case_queries,
    prob_wealth_at_least,
    wealth_enumeration,
)

F = Fraction

# Bernoulli(1/2) null and a Bernoulli(3/4) alternative on {0, 1}; mu = 1/2.
NULL = [(F(1, 2), F(0)), (F(1, 2), F(1))]
ALT = [(F(1, 4), F(0)), (F(3, 4), F(1))]
ALT2 = [(F(1, 10), F(0)), (F(9, 10), F(1))]
THREE = [(F(1, 4), F(0)), (F(1, 2), F(1, 2)), (F(1, 4), F(1))]
MU = F(1, 2)


def const_bet(lam: Fraction):
    return lambda _h: lam


def adaptive_bet(h: tuple) -> Fraction:
    # bets more after wins (newest outcome first), always within |bet*(y-mu)| <= 1/2 * ...
    if not h:
        return F(1, 1)
    return F(1, 1) if h[0] > MU else F(1, 2)


class SearchTests(unittest.TestCase):
    def test_dp_equals_ceil_log2(self) -> None:
        for n in range(1, 41):
            self.assertEqual(min_worst_case_queries(n), bisect_queries_needed(n), n)

    def test_boundaries_and_validation(self) -> None:
        self.assertEqual(bisect_queries_needed(1), 0)
        self.assertEqual(bisect_queries_needed(2), 1)
        self.assertEqual(bisect_queries_needed(2**10), 10)
        self.assertEqual(bisect_queries_needed(2**10 + 1), 11)
        with self.assertRaises(ValueError):
            bisect_queries_needed(0)
        with self.assertRaises(ValueError):
            min_worst_case_queries(0)


class LogInequalityTests(unittest.TestCase):
    def test_gap_nonnegative_and_zero_only_at_zero(self) -> None:
        for n in range(-50, 400):
            u = F(n, 100)
            if u < F(-1, 2):
                continue
            gap = log_wealth_gap(u)
            if u == 0:
                self.assertTrue(gap.a <= 0 <= gap.b)
            else:
                self.assertGreater(gap.a, 0, u)
        # boundary u = -1/2: log(1/2) + 1/2 + 1/4 = 0.0568... > 0
        self.assertGreater(log_wealth_gap(F(-1, 2)).a, 0)
        with self.assertRaises(ValueError):
            log_wealth_gap(F(-51, 100))


class MartingaleTests(unittest.TestCase):
    def test_expected_wealth_is_one_under_null(self) -> None:
        for law in (NULL, THREE):
            self.assertEqual(law_mean(law), MU)
            for n in range(0, 6):
                for bet in (const_bet(F(0)), const_bet(F(1)), const_bet(F(-1)), adaptive_bet):
                    self.assertEqual(expected_wealth(law, MU, bet, n), 1, (n,))

    def test_not_a_martingale_off_null(self) -> None:
        self.assertGreater(expected_wealth(ALT, MU, const_bet(F(1)), 4), 1)
        self.assertLess(expected_wealth(ALT, MU, const_bet(F(-1)), 4), 1)

    def test_type_one_error_at_most_alpha(self) -> None:
        for alpha in (F(1, 2), F(1, 5), F(1, 20)):
            for n in (1, 3, 5, 8):
                p = prob_wealth_at_least(NULL, MU, const_bet(F(1)), n, alpha)
                self.assertLessEqual(p, alpha)
                p2 = prob_wealth_at_least(NULL, MU, adaptive_bet, n, alpha)
                self.assertLessEqual(p2, alpha)

    def test_markov_bound_attained_by_single_step_bet(self) -> None:
        # n = 1, bet 2: K_1 = 2 with prob 1/2 (and 0 otherwise). alpha = 1/2: P(K >= 2) = 1/2 = alpha (equality).
        self.assertEqual(prob_wealth_at_least(NULL, MU, const_bet(F(2)), 1, F(1, 2)), F(1, 2))

    def test_negative_wealth_rejected(self) -> None:
        with self.assertRaises(ValueError):
            wealth_enumeration(NULL, MU, const_bet(F(3)), 1)
        with self.assertRaises(ValueError):
            wealth_enumeration([], MU, const_bet(F(1)), 1)
        with self.assertRaises(ValueError):
            wealth_enumeration([(F(1, 2), F(0)), (F(1, 3), F(1))], MU, const_bet(F(1)), 1)
        with self.assertRaises(ValueError):
            prob_wealth_at_least(NULL, MU, const_bet(F(1)), 2, F(1))


class PowerTests(unittest.TestCase):
    def test_expected_log_wealth_dominates_rate(self) -> None:
        for law in (ALT, ALT2):
            for lam in (F(1, 4), F(1, 2), F(1)):
                g = growth_rate_lower_bound(law, MU, lam)
                for n in range(0, 6):
                    value = expected_log_wealth_interval(law, MU, lam, n)
                    gap = value - iv.mpf(g.numerator) / iv.mpf(g.denominator) * n
                    if n == 0:
                        self.assertTrue(gap.a <= 0 <= gap.b)
                    else:  # strict: log(1+u) > u - u^2 for u != 0
                        self.assertGreater(gap.a, 0, (lam, n))

    def test_growth_rate_value(self) -> None:
        # ALT2: delta = 2/5, V = E (Y - 1/2)^2 = 1/4, so g(lam) = 2*lam/5 - lam^2/4
        self.assertEqual(growth_rate_lower_bound(ALT2, MU, F(1)), F(2, 5) - F(1, 4))
        self.assertEqual(growth_rate_lower_bound(ALT, MU, F(1)), F(0))  # delta = 1/4, V = 1/4
        # the null has no growth: delta = 0
        self.assertLessEqual(growth_rate_lower_bound(NULL, MU, F(1, 2)), 0)

    def test_expected_log_wealth_is_n_times_one_step(self) -> None:
        lam = F(1, 2)
        one = expected_log_wealth_interval(ALT, MU, lam, 1)
        for n in range(1, 6):
            diff = expected_log_wealth_interval(ALT, MU, lam, n) - n * one
            self.assertTrue(diff.a <= 0 <= diff.b)

    def test_chebyshev_bound_dominates_exact_failure_probability(self) -> None:
        nontrivial = 0
        for alpha, lam in ((F(1, 2), F(1, 2)), (F(1, 4), F(1)), (F(1, 4), F(1, 2))):
            g = growth_rate_lower_bound(ALT2, MU, lam)
            self.assertGreater(g, 0)
            for n in range(1, 12):
                bound = chebyshev_failure_bound(ALT2, MU, lam, alpha, n)
                if bound is None:
                    continue
                fail = 1 - prob_wealth_at_least(ALT2, MU, const_bet(lam), n, alpha)
                fail_iv = iv.mpf(fail.numerator) / iv.mpf(fail.denominator)
                self.assertGreaterEqual(bound.a, fail_iv.b, (alpha, lam, n))
                nontrivial += bound.b < 1
        self.assertGreater(nontrivial, 0)

    def test_chebyshev_requires_enough_samples(self) -> None:
        # too few samples: n*g <= log(1/alpha) gives no bound
        self.assertIsNone(chebyshev_failure_bound(ALT, MU, F(1, 4), F(1, 1000), 1))
        with self.assertRaises(ValueError):
            chebyshev_failure_bound(ALT, MU, F(1, 4), F(2), 3)
        with self.assertRaises(ValueError):
            chebyshev_failure_bound(ALT, MU, F(5), F(1, 10), 3)  # |lam (y - mu)| > 1/2

    def test_sample_size_for_expected_log(self) -> None:
        alpha, lam = F(1, 4), F(1)
        g = growth_rate_lower_bound(ALT2, MU, lam)
        n = min_samples_expected_log(alpha, g)
        target = iv.log(iv.mpf(4))
        gi = iv.mpf(g.numerator) / iv.mpf(g.denominator)
        self.assertGreaterEqual((n * gi - target).a, 0)
        self.assertLess(((n - 1) * gi - target).a, 0)
        self.assertGreaterEqual(
            float(expected_log_wealth_interval(ALT2, MU, lam, n).a), float(target.b)
        )
        with self.assertRaises(ValueError):
            min_samples_expected_log(alpha, F(0))
        with self.assertRaises(ValueError):
            min_samples_expected_log(F(1), F(1, 2))


class ExposureTests(unittest.TestCase):
    def test_threshold(self) -> None:
        self.assertEqual(bonferroni_e_threshold(F(1, 20), 1), F(20))
        self.assertEqual(bonferroni_e_threshold(F(1, 20), 5), F(100))
        for bad in ((F(0), 1), (F(1), 1), (F(1, 2), 0)):
            with self.assertRaises(ValueError):
                bonferroni_e_threshold(*bad)

    def test_random_families_respect_alpha(self) -> None:
        rng = random.Random(1234)
        for _ in range(300):
            size = rng.randint(2, 6)
            weights = [rng.randint(1, 9) for _ in range(size)]
            total = sum(weights)
            probs = [F(w, total) for w in weights]
            m = rng.randint(1, 4)
            evars = []
            for _j in range(m):
                raw = [F(rng.randint(0, 12)) for _ in range(size)]
                mean = sum((p * v for p, v in zip(probs, raw)), F(0))
                scale = mean if mean > 1 else F(1)
                evars.append([v / scale for v in raw])
            alpha = F(rng.choice((1, 2, 5, 10)), 20)
            thr = bonferroni_e_threshold(alpha, m)
            self.assertLessEqual(familywise_error(probs, evars, thr), alpha)

    def test_worst_case_attains_alpha_and_unadjusted_threshold_fails(self) -> None:
        # M disjoint events each of probability alpha/M, e_j = (M/alpha) * 1_{A_j}.
        alpha, m = F(1, 10), 4
        probs = [alpha / m] * m + [1 - alpha]
        evars = [[(F(m) / alpha) if w == j else F(0) for w in range(m + 1)] for j in range(m)]
        self.assertEqual(familywise_error(probs, evars, bonferroni_e_threshold(alpha, m)), alpha)
        # with unadjusted threshold 1/alpha and e_j = (1/alpha) 1_{A_j}, P(A_j) = alpha:
        probs2 = [alpha] * m + [1 - m * alpha]
        evars2 = [[(1 / alpha) if w == j else F(0) for w in range(m + 1)] for j in range(m)]
        self.assertEqual(familywise_error(probs2, evars2, 1 / alpha), m * alpha)
        self.assertGreater(m * alpha, alpha)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            familywise_error([F(1, 2), F(1, 3)], [[F(1), F(1)]], F(2))
        with self.assertRaises(ValueError):
            familywise_error([F(1, 2), F(1, 2)], [[F(3), F(0)]], F(2))  # expectation 3/2
        with self.assertRaises(ValueError):
            familywise_error([F(1, 2), F(1, 2)], [[F(-1), F(1)]], F(2))
        self.assertEqual(familywise_error([F(1)], [], F(2)), 0)


if __name__ == "__main__":
    unittest.main()
