"""Exact-arithmetic and boundary checks for results/certification-samples/PROOF.md."""

from __future__ import annotations

import itertools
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


class EnumerationOracleTests(unittest.TestCase):
    """Oracles that enumerate the actual product law on {0,1}^n (not the closed form)."""

    @staticmethod
    def _zero_prob(p: Fraction, n: int) -> Fraction:
        total = Fraction(0)
        for x in itertools.product((0, 1), repeat=n):
            if sum(x) == 0:
                w = Fraction(1)
                for xi in x:
                    w *= p if xi else 1 - p
                total += w
        return total

    def test_zero_violation_probability_by_enumeration(self) -> None:
        for n in range(0, 9):
            for p in (Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(9, 10)):
                self.assertEqual(self._zero_prob(p, n), zero_violation_prob(p, n))

    def test_sup_over_noncompliant_region_is_attained_at_alpha(self) -> None:
        # sup_{p >= alpha} P_p(0 violations) = (1-alpha)^n, attained at p = alpha.
        for alpha in (Fraction(1, 20), Fraction(1, 10), Fraction(1, 4)):
            for n in (1, 3, 6, 8):
                grid = [alpha + Fraction(k, 40) * (1 - alpha) for k in range(0, 40)]
                vals = [self._zero_prob(p, n) for p in grid]
                self.assertEqual(max(vals), (1 - alpha) ** n)
                self.assertEqual(vals[0], (1 - alpha) ** n)
                self.assertTrue(all(a >= b for a, b in zip(vals, vals[1:])))

    def test_certification_is_sound_for_every_noncompliant_p(self) -> None:
        for alpha, delta in ((Fraction(1, 4), Fraction(1, 5)), (Fraction(1, 2), Fraction(1, 8))):
            n = min_trials(alpha, delta)
            for k in range(0, 101):
                p = alpha + (1 - alpha) * Fraction(k, 100)
                self.assertLessEqual(self._zero_prob(p, n), delta)

    def test_detection_bounds_hold_for_the_exactly_optimal_test(self) -> None:
        # Le Cam: the best test has error sum = sum_x min(P1(x), P2(x)) (enumerated exactly).
        # Float inequalities below are exact-slack sanity checks (tolerance 1e-12).
        for n in range(1, 8):
            for p1, p2 in ((0.1, 0.3), (0.2, 0.5), (0.05, 0.1)):
                err = 0.0
                for x in itertools.product((0, 1), repeat=n):
                    a = b = 1.0
                    for xi in x:
                        a *= p1 if xi else 1 - p1
                        b *= p2 if xi else 1 - p2
                    err += min(a, b)
                delta = err / 2
                if not 0 < delta < 0.5:
                    continue
                nkl = n * bernoulli_kl(p1, p2)
                self.assertGreaterEqual(nkl + 1e-12, 2 * (1 - 2 * delta) ** 2)
                self.assertGreaterEqual(nkl + 1e-12, math.log(1 / (4 * delta * (1 - delta))))

    def test_boundary_alpha_delta_values(self) -> None:
        self.assertEqual(min_trials(Fraction(1, 2), Fraction(1, 2)), 1)
        self.assertEqual(zero_violation_prob(Fraction(1, 2), 0), 1)
        with self.assertRaises(ValueError):
            zero_violation_prob(Fraction(-1, 10), 3)
        with self.assertRaises(ValueError):
            zero_violation_prob(Fraction(11, 10), 3)
        self.assertEqual(zero_violation_prob(Fraction(0), 3), 1)
        self.assertEqual(zero_violation_prob(Fraction(1), 3), 0)
        with self.assertRaises(ValueError):
            zero_violation_prob(Fraction(1, 2), -1)


if __name__ == "__main__":
    unittest.main()
