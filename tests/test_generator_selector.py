"""Tests for the generator/selector decomposition, Best-of-K thresholds and scorer-noise regret.

Independent oracles: exact enumeration of all K-tuples of draws for the expected maximum, exact
integer search for the Best-of-K sample count, and exhaustive search over scorers and ties.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction
from itertools import product

from solved.generator_selector import (
    best_of_k_expected_max,
    best_of_k_sample_sandwich,
    capture_fraction,
    expected_max_bruteforce,
    layer_cake_parameters,
    min_samples_exact,
    regret_decomposition,
    scorer_noise_regret,
)

F = Fraction


class DecompositionTests(unittest.TestCase):
    def test_regret_decomposition_exact(self) -> None:
        weights = [F(1, 4), F(1, 4), F(1, 2)]
        q_sel = [F(3, 5), F(7, 10), F(4, 5)]
        q_max = [F(4, 5), F(9, 10), F(9, 10)]
        total, gen_gap, sel_regret = regret_decomposition(weights, q_sel, q_max)
        self.assertEqual(total, gen_gap + sel_regret)
        self.assertGreaterEqual(gen_gap, 0)
        self.assertGreaterEqual(sel_regret, 0)
        # independent computation: enumerate the three instances
        self.assertEqual(total, sum(w * (1 - s) for w, s in zip(weights, q_sel, strict=True)))

    def test_degenerate_cases(self) -> None:
        # perfect generator and perfect selector: zero shortfall
        self.assertEqual(regret_decomposition([F(1)], [F(1)], [F(1)]), (0, 0, 0))
        # selector as good as the ceiling: zero selector regret
        total, gap, reg = regret_decomposition([F(1, 2), F(1, 2)], [F(1, 2), F(1)], [F(1, 2), F(1)])
        self.assertEqual((total, gap, reg), (F(1, 4), F(1, 4), 0))

    def test_random_decomposition(self) -> None:
        rng = random.Random(4)
        for _ in range(40):
            n = rng.randint(1, 6)
            raw = [rng.randint(1, 9) for _ in range(n)]
            weights = [F(r, sum(raw)) for r in raw]
            q_max = [F(rng.randint(0, 10), 10) for _ in range(n)]
            q_sel = [F(rng.randint(0, int(m * 10)), 10) for m in q_max]
            total, gap, reg = regret_decomposition(weights, q_sel, q_max)
            self.assertEqual(total, gap + reg)
            self.assertTrue(gap >= 0 and reg >= 0)


class BestOfKTests(unittest.TestCase):
    def test_threshold_matches_exact_integer_search(self) -> None:
        for p in (F(1, 100), F(1, 10), F(1, 4), F(1, 2), F(4, 5)):
            for delta in (F(1, 100), F(1, 20), F(1, 5)):
                n = min_samples_exact(p, delta)
                self.assertLessEqual((1 - p) ** n, delta)
                if n > 0:
                    self.assertGreater((1 - p) ** (n - 1), delta)
                lower, k_star, upper = best_of_k_sample_sandwich(p, delta)
                # n = ceil(K*): K* lies in (n-1, n] (rigorous interval comparisons)
                self.assertTrue(k_star.b > n - 1 and k_star.a <= n)
                # the sandwich, rigorously (strict for p > 0)
                self.assertTrue(lower.b < k_star.a)
                self.assertTrue(k_star.b < upper.a)

    def test_boundary_p_close_to_one_and_delta_close_to_one(self) -> None:
        self.assertEqual(min_samples_exact(F(99, 100), F(1, 2)), 1)
        self.assertEqual(min_samples_exact(F(1, 2), F(99, 100)), 1)
        # delta just below one: one sample already suffices when 1 - p <= delta
        self.assertEqual(min_samples_exact(F(1, 1000), F(999, 1000)), 1)

    def test_layer_cake_matches_enumeration_of_all_k_tuples(self) -> None:
        rng = random.Random(8)
        for _ in range(25):
            n = rng.randint(1, 4)
            values = [F(rng.randint(0, 10), 10) for _ in range(n)]
            raw = [rng.randint(1, 5) for _ in range(n)]
            probs = [F(r, sum(raw)) for r in raw]
            deltas, cdfs = layer_cake_parameters(values, probs)
            for k in range(1, 5):
                self.assertEqual(
                    best_of_k_expected_max(deltas, cdfs, k),
                    expected_max_bruteforce(values, probs, k),
                )

    def test_diminishing_returns_and_ceiling_on_enumerated_distributions(self) -> None:
        values = [F(1, 5), F(3, 5), F(9, 10)]
        probs = [F(1, 2), F(3, 10), F(1, 5)]
        mus = [expected_max_bruteforce(values, probs, k) for k in range(1, 8)]
        gains = [b - a for a, b in zip(mus, mus[1:], strict=False)]
        self.assertTrue(all(g >= 0 for g in gains))
        self.assertTrue(all(g2 <= g1 for g1, g2 in zip(gains, gains[1:], strict=False)))
        for k, mu in enumerate(mus[1:], start=1):
            # (K+1) * g(K) <= mu(K+1) <= 1 with K = k
            self.assertLessEqual((k + 1) * gains[k - 1], mu)
            self.assertLessEqual(mu, 1)

    def test_degenerate_point_mass_has_zero_gain(self) -> None:
        values, probs = [F(7, 10)], [F(1)]
        self.assertEqual(expected_max_bruteforce(values, probs, 3), F(7, 10))
        deltas, cdfs = layer_cake_parameters(values, probs)
        self.assertEqual(best_of_k_expected_max(deltas, cdfs, 5), F(7, 10))


class CaptureAndScorerTests(unittest.TestCase):
    def test_capture_fraction(self) -> None:
        kappa = capture_fraction(F(1, 2), F(3, 4), F(9, 10))
        self.assertEqual(kappa, F(5, 8))
        self.assertEqual(F(1, 2) + kappa * (F(9, 10) - F(1, 2)), F(3, 4))
        self.assertEqual(capture_fraction(F(0), F(0), F(1)), 0)
        self.assertEqual(capture_fraction(F(0), F(1), F(1)), 1)

    def test_scorer_noise_witness_and_exhaustive_search(self) -> None:
        eps = F(3, 20)
        q = [2 * eps, F(0)]
        s_hat = [eps, eps]
        _, _, reg, max_err = scorer_noise_regret(q, s_hat, prefer_last=True)
        self.assertEqual(max_err, eps)
        self.assertEqual(reg, 2 * eps)  # attained (tie broken against the best candidate)
        # exhaustive: all scorers on a grid with error <= eps over 3 candidates, any argmax
        grid = [F(i, 10) for i in range(0, 5)]
        eps2 = F(1, 10)
        worst = F(0)
        q3 = [F(4, 10), F(2, 10), F(0)]
        for s3 in product(grid, repeat=3):
            if any(abs(s - qq) > eps2 for s, qq in zip(s3, q3, strict=True)):
                continue
            top = max(s3)
            for k_sel, s in enumerate(s3):
                if s == top:
                    worst = max(worst, max(q3) - q3[k_sel])
                    # strict margin 2*eps2 = 1/5 < every gap here? gaps are 2/10 and 4/10
                    self.assertLessEqual(max(q3) - q3[k_sel], 2 * eps2)
        self.assertEqual(worst, 2 * eps2)

    def test_strict_margin_forces_identification(self) -> None:
        q = [F(9, 10), F(5, 10), F(2, 10)]
        s = [F(8, 10), F(6, 10), F(3, 10)]
        k_opt, k_sel, reg, max_err = scorer_noise_regret(q, s)
        self.assertEqual((k_opt, k_sel, reg, max_err), (0, 0, 0, F(1, 10)))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            best_of_k_sample_sandwich(F(0), F(1, 20))
        with self.assertRaises(ValueError):
            min_samples_exact(F(1, 2), F(1))
        with self.assertRaises(ValueError):
            capture_fraction(F(1, 2), F(1, 2), F(1, 2))
        with self.assertRaises(ValueError):
            regret_decomposition([F(1, 2)], [F(1, 2)], [F(1, 2)])
        with self.assertRaises(ValueError):
            expected_max_bruteforce([F(2)], [F(1)], 2)
        with self.assertRaises(ValueError):
            scorer_noise_regret([], [])


if __name__ == "__main__":
    unittest.main()
