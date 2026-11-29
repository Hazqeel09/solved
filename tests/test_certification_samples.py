"""Exact-arithmetic and boundary checks for results/certification-samples/PROOF.md."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.certification import (
    bernoulli_kl,
    bound_holds,
    detection_lower_bound,
    detection_lower_bound_bh,
    detection_lower_bound_pinsker,
    log_ratio_doubled,
    min_trials,
    zero_violation_doubled_prob,
    zero_violation_halved_prob,
    zero_violation_prob,
)

GRID = [
    (Fraction(a), Fraction(d))
    for a in ("0.01", "0.02", "0.05", "0.1", "0.2")
    for d in ("0.2", "0.1", "0.05", "0.01")
]


class CertificationSamplesTests(unittest.TestCase):
    def test_min_trials_is_the_exact_tightest_integer(self) -> None:
        for alpha, delta in GRID:
            n = min_trials(alpha, delta)
            self.assertTrue(bound_holds(alpha, delta, n), (alpha, delta))
            self.assertFalse(bound_holds(alpha, delta, n - 1), (alpha, delta))

    def test_exact_power_boundary_cases(self) -> None:
        # Exact equalities (1 - alpha)^n == delta must not suffer floating-point off-by-one.
        exact_cases = [
            (Fraction(1, 2), Fraction(1, 8), 3),
            (Fraction(1, 2), Fraction(1, 1024), 10),
            (Fraction(1, 10), Fraction(81, 100), 2),
            (Fraction(1, 10), Fraction(729, 1000), 3),
            (Fraction(1, 3), Fraction(16, 81), 4),
        ]
        for alpha, delta, expected_n in exact_cases:
            self.assertEqual(min_trials(alpha, delta), expected_n)
            self.assertEqual(zero_violation_prob(alpha, expected_n), delta)
            self.assertTrue(bound_holds(alpha, delta, expected_n))
            self.assertFalse(bound_holds(alpha, delta, expected_n - 1))

    def test_rule_of_three_reference_values(self) -> None:
        self.assertEqual(min_trials("0.05", "0.05"), 59)
        self.assertEqual(min_trials("0.01", "0.05"), 299)
        self.assertEqual(min_trials("0.05", "0.01"), 90)
        self.assertEqual(min_trials("0.01", "0.01"), 459)

    def test_min_trials_monotone_in_parameters(self) -> None:
        for alpha, delta in GRID:
            self.assertGreaterEqual(min_trials(alpha / 2, delta), min_trials(alpha, delta))
            self.assertGreaterEqual(min_trials(alpha, delta / 2), min_trials(alpha, delta))

    def test_invalid_parameters_are_rejected(self) -> None:
        for bad in ("0", "1", "-0.1", "1.5"):
            with self.assertRaises(ValueError):
                min_trials(bad, "0.05")
            with self.assertRaises(ValueError):
                min_trials("0.05", bad)
        with self.assertRaises(ValueError):
            bound_holds("0.05", "0.05", -1)
        with self.assertRaises(ValueError):
            detection_lower_bound_pinsker(0.05, 0.10, 0.5)
        with self.assertRaises(ValueError):
            detection_lower_bound_bh(0.05, 0.10, 0.5)
        with self.assertRaises(ValueError):
            detection_lower_bound_bh(0.05, 0.05, 0.05)

    def test_log_ratio_doubled_exceeds_two(self) -> None:
        for alpha in (0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.49):
            self.assertGreater(log_ratio_doubled(alpha), 2.0)

    def test_theorem_4a_doubled_rate_bounds(self) -> None:
        for alpha, delta in GRID:
            n = min_trials(alpha, delta)
            p_alpha = zero_violation_prob(alpha, n)
            p_2alpha = zero_violation_doubled_prob(alpha, delta)
            self.assertLess(p_2alpha, delta**2)
            self.assertLess(abs(p_alpha - p_2alpha), delta)

    def test_theorem_4b_halved_rate_certification_ceiling(self) -> None:
        c = math.log(3.0 / 4.0) / math.log(0.5)
        self.assertGreater(c, 2.0 / 5.0)
        for alpha, delta in GRID:
            prob_halved = float(zero_violation_halved_prob(alpha, delta))
            self.assertLessEqual(prob_halved, float(delta) ** c + 1e-15)
            self.assertLess(prob_halved, float(delta) ** (2.0 / 5.0))

    def test_detection_bounds_and_worked_table(self) -> None:
        self.assertEqual(detection_lower_bound_pinsker(0.05, 0.10, 0.05), 97)
        self.assertEqual(detection_lower_bound_bh(0.05, 0.10, 0.05), 100)
        self.assertEqual(detection_lower_bound_pinsker(0.01, 0.02, 0.05), 520)
        self.assertEqual(detection_lower_bound_bh(0.01, 0.02, 0.05), 533)
        self.assertEqual(detection_lower_bound_pinsker(0.05, 0.10, 0.01), 115)
        self.assertEqual(detection_lower_bound_bh(0.05, 0.10, 0.01), 194)
        self.assertEqual(detection_lower_bound_pinsker(0.01, 0.02, 0.01), 616)
        self.assertEqual(detection_lower_bound_bh(0.01, 0.02, 0.01), 1036)
        # Bretagnolle-Huber strictly dominates Pinsker at small delta (<= 0.05).
        for alpha, delta in GRID:
            if delta <= Fraction(1, 20):
                self.assertGreaterEqual(
                    detection_lower_bound_bh(float(alpha), 2.0 * float(alpha), float(delta)),
                    detection_lower_bound_pinsker(float(alpha), 2.0 * float(alpha), float(delta)),
                )
            self.assertGreaterEqual(
                detection_lower_bound(float(alpha), float(delta)), min_trials(alpha, delta)
            )
            if delta <= Fraction(1, 10):
                self.assertGreater(
                    detection_lower_bound(float(alpha), float(delta)), min_trials(alpha, delta)
                )

    def test_kl_matches_hand_computation(self) -> None:
        self.assertAlmostEqual(bernoulli_kl(0.05, 0.10), 0.016707, delta=1e-6)
        for a in (0.01, 0.1, 0.4):
            self.assertAlmostEqual(bernoulli_kl(a, a), 0.0, delta=1e-12)


if __name__ == "__main__":
    unittest.main()
