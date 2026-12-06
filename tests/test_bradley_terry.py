"""Tests for Bradley-Terry / Elo: logistic facts, Hoeffding sample size, Elo update moments."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.bradley_terry import (
    bt_nll_and_derivatives,
    bt_win_prob,
    elo_step_distribution,
    elo_step_stats,
    hoeffding_sufficient_samples,
    majority_error_exact,
)
from solved.mpmath_scope import iv_workprec


def _enumerated_error(mu: Fraction, n: int) -> Fraction:
    """Brute-force P(2 wins <= n) over all 2^n outcome vectors (no binomial formula)."""
    total = Fraction(0)
    for outcome in itertools.product((0, 1), repeat=n):
        weight = Fraction(1)
        for bit in outcome:
            weight *= mu if bit else 1 - mu
        if 2 * sum(outcome) <= n:
            total += weight
    return total


@iv_workprec(80)
def _hoeffding_bound_upper_ok(tail: Fraction, mu: Fraction, n: int) -> bool:
    """Rigorous check tail <= exp(-2 n (mu - 1/2)^2) with interval arithmetic."""
    m = iv.mpf(mu.numerator) / iv.mpf(mu.denominator) - iv.mpf(1) / 2
    bound = iv.exp(-2 * n * m * m)
    t = iv.mpf(tail.numerator) / iv.mpf(tail.denominator)
    return bound.a >= t.b


class BradleyTerryTests(unittest.TestCase):
    def test_logit_transitivity_symmetry_float_sanity(self) -> None:
        # Float sanity check with tolerance (not a certificate).
        rng = random.Random(1)
        for _ in range(50):
            r1, r2, r3 = (rng.uniform(-6, 6) for _ in range(3))
            p12, p23, p13 = bt_win_prob(r1, r2), bt_win_prob(r2, r3), bt_win_prob(r1, r3)
            self.assertAlmostEqual(p12 + bt_win_prob(r2, r1), 1.0, places=12)
            self.assertAlmostEqual(
                math.log(p13 / (1 - p13)),
                math.log(p12 / (1 - p12)) + math.log(p23 / (1 - p23)),
                places=9,
            )

    def test_cycle_wall_exact(self) -> None:
        # sigma(d) <= 1/2 iff d <= 0, and the three cyclic differences sum to 0, so one is <= 0.
        rng = random.Random(2)
        for _ in range(500):
            r = [Fraction(rng.randint(-50, 50), rng.randint(1, 9)) for _ in range(3)]
            diffs = [r[0] - r[1], r[1] - r[2], r[2] - r[0]]
            self.assertEqual(sum(diffs), 0)
            self.assertTrue(min(diffs) <= 0)
        # Boundary: all ratings equal gives all probabilities exactly 1/2.
        self.assertEqual(bt_win_prob(3.0, 3.0), 0.5)
        # Strict RPS cycle needs all three > 1/2: impossible for 1D ratings (float sanity).
        grid = [x / 2 for x in range(-6, 7)]
        for a, b, c in itertools.product(grid, repeat=3):
            self.assertLessEqual(min(bt_win_prob(a, b), bt_win_prob(b, c), bt_win_prob(c, a)), 0.5)

    def test_nll_derivatives_against_finite_differences(self) -> None:
        eps = 1e-6
        for x in (-5.0, -0.3, 0.0, 0.7, 4.0):
            _, d1, d2 = bt_nll_and_derivatives(x)
            n_p, d1_p, _ = bt_nll_and_derivatives(x + eps)
            n_m, d1_m, _ = bt_nll_and_derivatives(x - eps)
            self.assertAlmostEqual(d1, (n_p - n_m) / (2 * eps), places=6)
            self.assertAlmostEqual(d2, (d1_p - d1_m) / (2 * eps), places=6)
            self.assertGreater(d2, 0.0)
            self.assertLessEqual(d2, 0.25)
        self.assertEqual(bt_nll_and_derivatives(0.0)[2], 0.25)  # the 1/4 bound is attained at 0
        # numerically stable for large |d|
        self.assertTrue(math.isfinite(bt_nll_and_derivatives(-800.0)[0]))
        self.assertEqual(bt_win_prob(-800.0, 0.0), 0.0)

    @iv_workprec(80)
    def test_margin_bound_interval_arithmetic(self) -> None:
        for delta in (Fraction(1, 100), Fraction(1, 2), Fraction(1), Fraction(7, 2), Fraction(20)):
            d = iv.mpf(delta.numerator) / iv.mpf(delta.denominator)
            margin = 1 / (1 + iv.exp(-d)) - iv.mpf(1) / 2
            self.assertGreater(margin.a, 0)
            self.assertLess(margin.b, (d / 4).b)

    def test_exact_tail_matches_enumeration_and_hoeffding(self) -> None:
        for mu in (Fraction(1, 2), Fraction(3, 5), Fraction(2, 3), Fraction(9, 10), Fraction(1)):
            for n in range(0, 11):
                exact = majority_error_exact(mu, n)
                self.assertEqual(exact, _enumerated_error(mu, n))
        for mu in (Fraction(1, 2), Fraction(11, 20), Fraction(3, 5), Fraction(4, 5)):
            for n in (1, 2, 5, 10, 25, 60, 101):
                self.assertTrue(
                    _hoeffding_bound_upper_ok(majority_error_exact(mu, n), mu, n), (mu, n)
                )
        # n = 0: at most half of zero games are won, so the event has probability 1 = bound e^0.
        self.assertEqual(majority_error_exact(Fraction(3, 5), 0), 1)

    def test_sufficient_size_is_sufficient_but_slack(self) -> None:
        for mu, delta in ((Fraction(3, 5), 0.05), (Fraction(7, 10), 0.01), (Fraction(11, 20), 0.2)):
            margin = float(mu - Fraction(1, 2))
            n = math.ceil(hoeffding_sufficient_samples(margin, delta))
            self.assertLessEqual(
                majority_error_exact(mu, n), Fraction(delta).limit_denominator(10**9)
            )
            # exact minimal size is no larger than the Hoeffding size (and strictly smaller here)
            n_min = next(
                k
                for k in range(0, n + 1)
                if majority_error_exact(mu, k) <= Fraction(delta).limit_denominator(10**9)
            )
            self.assertLess(n_min, n)
        # 1/margin^2 scaling of the Hoeffding size
        ratio = hoeffding_sufficient_samples(0.05, 0.1) / hoeffding_sufficient_samples(0.1, 0.1)
        self.assertAlmostEqual(ratio, 4.0, places=12)

    def test_elo_update_moments_by_enumeration(self) -> None:
        rng = random.Random(3)
        cases = [(Fraction(32), Fraction(1, 2), Fraction(1, 2))]
        cases += [
            (
                Fraction(rng.randint(1, 40)),
                Fraction(rng.randint(1, 9), 10),
                Fraction(rng.randint(0, 10), 10),
            )
            for _ in range(60)
        ]
        cases += [
            (Fraction(16), Fraction(1, 3), Fraction(0)),
            (Fraction(16), Fraction(1, 3), Fraction(1)),
        ]
        for k, p, pt in cases:
            law = elo_step_distribution(k, p, pt)
            self.assertEqual(sum(w for w, _ in law), 1)
            mean = sum(w * v for w, v in law)
            var = sum(w * (v - mean) ** 2 for w, v in law)
            drift, var_formula = elo_step_stats(k, p, pt)
            self.assertEqual(mean, drift)
            self.assertEqual(var, var_formula)
            self.assertLessEqual(var, k * k / 4)
            self.assertTrue(all(abs(v) < k for _, v in law))
            self.assertEqual(drift == 0, p == pt)
        self.assertEqual(
            elo_step_stats(Fraction(32), Fraction(1, 2), Fraction(1, 2))[1], Fraction(256)
        )

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            hoeffding_sufficient_samples(0.0, 0.05)
        with self.assertRaises(ValueError):
            hoeffding_sufficient_samples(0.1, 1.0)
        with self.assertRaises(ValueError):
            majority_error_exact(Fraction(3, 2), 4)
        with self.assertRaises(ValueError):
            majority_error_exact(Fraction(1, 2), -1)
        with self.assertRaises(ValueError):
            elo_step_stats(Fraction(0), Fraction(1, 2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            elo_step_stats(Fraction(10), Fraction(1), Fraction(1, 2))
        with self.assertRaises(ValueError):
            elo_step_distribution(Fraction(10), Fraction(1, 2), Fraction(3, 2))


if __name__ == "__main__":
    unittest.main()
