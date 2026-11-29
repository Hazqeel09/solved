"""Verification tests for results/cohort-classification-cost/PROOF.md."""

from __future__ import annotations

import math
import random
import unittest

from solved.classification_cost import (
    adaptive_cohort_lower,
    bound_ratio,
    boundary_error_rate,
    necessary_measurements,
    per_design_necessary,
    per_design_sufficient,
    sufficient_measurements,
    sym_kl,
)


def _bin_kl(a: float, b: float) -> float:
    out = 0.0
    if a > 0.0:
        out += a * math.log(a / b)
    if a < 1.0:
        out += (1.0 - a) * math.log((1.0 - a) / (1.0 - b))
    return out


class CohortClassificationCostTests(unittest.TestCase):
    def test_worked_table_values_unit_snr(self) -> None:
        # Normalized at sigma = 1.0, gap = 1.0
        expected = [
            (10, 0.05, 21.20, 41.73, 42.39, 1.0157),
            (50, 0.05, 21.20, 54.94, 55.26, 1.0058),
            (100, 0.01, 36.03, 73.63, 73.68, 1.0008),
            (1000, 0.01, 36.03, 92.06, 92.10, 1.0005),
        ]
        for n, delta, exp_adapt, exp_fwer, exp_suff, exp_ratio in expected:
            self.assertAlmostEqual(
                adaptive_cohort_lower(n, 1.0, 1.0, delta) / n, exp_adapt, delta=0.01
            )
            self.assertAlmostEqual(
                necessary_measurements(n, 1.0, 1.0, delta) / n, exp_fwer, delta=0.01
            )
            self.assertAlmostEqual(per_design_sufficient(n, 1.0, 1.0, delta), exp_suff, delta=0.01)
            self.assertAlmostEqual(bound_ratio(n, delta), exp_ratio, delta=1e-4)

    def test_adaptive_transportation_lemma_on_concrete_decision_tree(self) -> None:
        # Two-arm adaptive Bernoulli protocol (horizon 3): pull arm 0; if 1, pull arm 0 again
        # (stop 0.9 on 1, else pull arm 1 and output 0.6/0.2); if 0, pull arm 1 (stop 0.7/0.1).
        def evaluate(p0: float, p1: float) -> tuple[float, float, float]:
            dec_1 = p0 * 0.9 + (1.0 - p0) * (p1 * 0.6 + (1.0 - p1) * 0.2)
            n0_1 = 1.0 + 1.0
            n1_1 = (1.0 - p0) * 1.0
            dec_0 = p1 * 0.7 + (1.0 - p1) * 0.1
            n0_0 = 1.0
            n1_0 = 1.0
            dec = p0 * dec_1 + (1.0 - p0) * dec_0
            en0 = p0 * n0_1 + (1.0 - p0) * n0_0
            en1 = p0 * n1_1 + (1.0 - p0) * n1_0
            return dec, en0, en1

        rng = random.Random(42)
        for _ in range(100):
            p0, p1 = rng.uniform(0.1, 0.9), rng.uniform(0.1, 0.9)
            q0, q1 = rng.uniform(0.1, 0.9), rng.uniform(0.1, 0.9)
            dec_p, en0, en1 = evaluate(p0, p1)
            dec_q, _, _ = evaluate(q0, q1)
            lhs = _bin_kl(dec_p, dec_q)
            rhs = en0 * _bin_kl(p0, q0) + en1 * _bin_kl(p1, q1)
            self.assertLessEqual(lhs, rhs + 1e-12)

    def test_ordering_and_tight_ratio_convergence(self) -> None:
        for n in (1, 2, 10, 50, 200, 1000):
            for delta in (0.2, 0.1, 0.05, 0.01, 0.001):
                adapt = adaptive_cohort_lower(n, 0.5, 0.2, delta)
                fwer = necessary_measurements(n, 0.5, 0.2, delta)
                suff = sufficient_measurements(n, 0.5, 0.2, delta)
                self.assertLessEqual(adapt, fwer + 1e-9)
                self.assertLess(fwer, suff)
                eps_star = boundary_error_rate(n, delta)
                self.assertGreaterEqual(eps_star, delta / n - 1e-15)
                self.assertLessEqual(eps_star, -math.log(1.0 - delta) / n + 1e-15)
                self.assertLess(sym_kl(eps_star), math.log(n / delta))
        # Asymptotic constant-1 tightness as delta -> 0+ and N -> inf
        self.assertLess(bound_ratio(10000, 1e-4), 1.0001)
        self.assertLess(bound_ratio(10, 1e-6), 1.0001)

    def test_product_separable_fwer_jensen_bound_on_random_allocations(self) -> None:
        rng = random.Random(7)
        for n in (3, 10, 25):
            for delta in (0.05, 0.01):
                raw = [rng.uniform(0.2, 3.0) for _ in range(n)]
                scale = -math.log(1.0 - delta) / sum(raw)
                eps_list = [1.0 - math.exp(-w * scale) for w in raw]
                if any(e > 0.5 for e in eps_list):
                    continue
                prod_ok = math.prod(1.0 - e for e in eps_list)
                self.assertTrue(math.isclose(prod_ok, 1.0 - delta, rel_tol=1e-12, abs_tol=0.0))
                total_cost = sum(per_design_necessary(1.0, 1.0, e) for e in eps_list)
                self.assertGreaterEqual(
                    total_cost, necessary_measurements(n, 1.0, 1.0, delta) - 1e-9
                )

    def test_quadratic_scaling_in_noise_over_gap(self) -> None:
        base = necessary_measurements(20, 0.5, 0.1, 0.05)
        doubled_sigma = necessary_measurements(20, 1.0, 0.1, 0.05)
        halved_gap = necessary_measurements(20, 0.5, 0.05, 0.05)
        self.assertTrue(math.isclose(doubled_sigma / base, 4.0, rel_tol=1e-12, abs_tol=0.0))
        self.assertTrue(math.isclose(halved_gap / base, 4.0, rel_tol=1e-12, abs_tol=0.0))

    def test_invalid_parameters_rejected(self) -> None:
        with self.assertRaises(ValueError):
            necessary_measurements(0, 1.0, 0.5, 0.05)
        with self.assertRaises(ValueError):
            necessary_measurements(10, -1.0, 0.5, 0.05)
        with self.assertRaises(ValueError):
            necessary_measurements(10, 1.0, 0.0, 0.05)
        with self.assertRaises(ValueError):
            necessary_measurements(10, 1.0, 0.5, 0.0)
        with self.assertRaises(ValueError):
            necessary_measurements(10, 1.0, 0.5, 0.5)
        with self.assertRaises(ValueError):
            sym_kl(0.0)
        with self.assertRaises(ValueError):
            sym_kl(0.6)


if __name__ == "__main__":
    unittest.main()
