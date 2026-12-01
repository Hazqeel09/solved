"""Tests for generator-vs-selector regret, Best-of-K walls, and scorer noise bounds."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.generator_selector import (
    best_of_k_expected_max,
    best_of_k_sample_sandwich,
    capture_fraction,
    regret_decomposition,
    scorer_noise_regret,
)


class GeneratorSelectorTests(unittest.TestCase):
    def test_regret_decomposition_exact(self) -> None:
        weights = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
        q_sel = [Fraction(3, 5), Fraction(7, 10), Fraction(4, 5)]
        q_max = [Fraction(4, 5), Fraction(9, 10), Fraction(9, 10)]
        total, gen_gap, sel_regret = regret_decomposition(weights, q_sel, q_max)
        self.assertEqual(total, gen_gap + sel_regret)
        self.assertGreaterEqual(gen_gap, 0)
        self.assertGreaterEqual(sel_regret, 0)

    def test_best_of_k_sample_sandwich(self) -> None:
        for p in (0.01, 0.1, 0.25, 0.5, 0.8):
            for delta in (0.01, 0.05, 0.2):
                lo, k_star, hi = best_of_k_sample_sandwich(p, delta)
                self.assertLessEqual(lo, k_star + 1e-12)
                self.assertLessEqual(k_star, hi + 1e-12)
                self.assertAlmostEqual(1.0 - (1.0 - p) ** k_star, 1.0 - delta, places=12)

    def test_oracle_diminishing_returns_and_harmonic_ceiling(self) -> None:
        # Discrete support {0.2, 0.6, 0.9} with probabilities (0.5, 0.3, 0.2)
        deltas = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 10)]
        cdfs = [Fraction(0), Fraction(1, 2), Fraction(4, 5)]
        prev_gain = None
        for k in range(1, 10):
            mu_k = best_of_k_expected_max(deltas, cdfs, k)
            mu_prev = best_of_k_expected_max(deltas, cdfs, k - 1)
            gain = mu_k - mu_prev
            self.assertGreaterEqual(gain, 0)
            self.assertLessEqual(k * gain, mu_k)
            self.assertLessEqual(mu_k, 1)
            if prev_gain is not None:
                self.assertLessEqual(gain, prev_gain)
            prev_gain = gain

    def test_capture_fraction_and_scorer_noise_sharpness(self) -> None:
        kappa = capture_fraction(Fraction(1, 2), Fraction(3, 4), Fraction(9, 10))
        self.assertEqual(kappa, Fraction(5, 8))
        self.assertEqual(
            Fraction(1, 2) + kappa * (Fraction(9, 10) - Fraction(1, 2)), Fraction(3, 4)
        )

        # Exact 2*eps worst-case attainment witness
        eps = Fraction(3, 20)
        q = [2 * eps, Fraction(0)]
        s_hat = [eps, eps]
        k_opt, k_sel, reg, max_err = scorer_noise_regret(q, s_hat)
        self.assertEqual(max_err, eps)
        self.assertLessEqual(reg, 2 * max_err)
        self.assertEqual(q[0] - q[1], 2 * eps)
        # Strict margin > 2*eps guarantees exact top-1 recovery
        q2 = [Fraction(9, 10), Fraction(5, 10), Fraction(2, 10)]
        s2 = [Fraction(8, 10), Fraction(6, 10), Fraction(3, 10)]
        k_opt2, k_sel2, reg2, max_err2 = scorer_noise_regret(q2, s2)
        self.assertEqual(k_opt2, k_sel2)
        self.assertEqual(reg2, 0)
        self.assertEqual(max_err2, Fraction(1, 10))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            best_of_k_sample_sandwich(0.0, 0.05)
        with self.assertRaises(ValueError):
            best_of_k_sample_sandwich(0.5, 1.0)
        with self.assertRaises(ValueError):
            capture_fraction(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            regret_decomposition([Fraction(1, 2)], [Fraction(1, 2)], [Fraction(1, 2)])


if __name__ == "__main__":
    unittest.main()
