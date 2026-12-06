"""Tests for solved.fed_compress against exact enumeration of the actual compressors."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.fed_compress import (
    averaged_compression_error,
    client_drift_decomposition,
    error_feedback_radius_interval,
    error_feedback_run,
    min_discarded_energy_bruteforce,
    optimal_local_steps,
    randk_outcomes,
    sqnorm,
    topk_compress,
    topk_tail_ratio,
)
from solved.mpmath_scope import iv_workprec

F = Fraction


def rand_vec(rng: random.Random, d: int) -> list[Fraction]:
    return [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(d)]


class TopKTests(unittest.TestCase):
    def test_contraction_and_optimality_against_all_subsets(self) -> None:
        rng = random.Random(1)
        for _ in range(60):
            d = rng.randint(1, 7)
            vec = rand_vec(rng, d)
            for k in range(d + 1):
                disc, ceil = topk_tail_ratio(vec, k)
                self.assertLessEqual(disc, ceil)
                # actual Top-k attains the minimum discarded energy over all k-subsets
                self.assertEqual(disc, min_discarded_energy_bruteforce(vec, k))

    def test_equality_for_constant_vector_and_boundaries(self) -> None:
        vec = [F(3)] * 6
        for k in range(7):
            disc, ceil = topk_tail_ratio(vec, k)
            self.assertEqual(disc, ceil)  # contraction constant 1 - k/d is attained here
        self.assertEqual(topk_tail_ratio([F(1), F(2)], 0), (F(5), F(5)))
        self.assertEqual(topk_tail_ratio([F(1), F(2)], 2)[0], 0)
        self.assertEqual(topk_compress([F(0)] * 3, 2), (F(0),) * 3)

    def test_slack_case(self) -> None:
        disc, ceil = topk_tail_ratio([F(10), F(1), F(1), F(1)], 1)
        self.assertLess(disc, ceil)


class ParallelVarianceTests(unittest.TestCase):
    def test_rand_k_is_unbiased_with_variance_omega(self) -> None:
        v = [F(1), F(-2), F(3)]
        for k in (1, 2, 3):
            law = randk_outcomes(v, k)
            self.assertEqual(sum(p for p, _ in law), 1)
            mean = [sum(p * y[j] for p, y in law) for j in range(3)]
            self.assertEqual(mean, v)
            var = sum(p * sqnorm([a - b for a, b in zip(y, v, strict=True)]) for p, y in law)
            self.assertEqual(var, (F(3, k) - 1) * sqnorm(v))

    def test_average_of_independent_compressors_exact_enumeration(self) -> None:
        clients = [[F(1), F(2), F(-1)], [F(0), F(3), F(2)], [F(-2), F(1), F(1)]]
        for k in (1, 2, 3):
            total, formula = averaged_compression_error(clients, k)
            self.assertEqual(total, formula)  # E||avg err||^2 = (1/M^2) sum var_i
            omega = F(3, k) - 1
            g2 = max(sqnorm(v) for v in clients)
            m = len(clients)
            self.assertLessEqual(total, omega / m * g2)
        # k = d: no compression error at all
        self.assertEqual(averaged_compression_error(clients, 3)[0], 0)

    def test_strict_improvement_over_single_client(self) -> None:
        v = [F(2), F(-1), F(1), F(3)]
        single = averaged_compression_error([v], 1)[0]
        three = averaged_compression_error([v, v, v], 1)[0]
        self.assertLess(three, single)
        self.assertEqual(three * 3, single)


class DriftTests(unittest.TestCase):
    def test_decomposition_exact_random(self) -> None:
        rng = random.Random(4)
        for _ in range(40):
            m, d = rng.randint(1, 5), rng.randint(1, 4)
            grads = [rand_vec(rng, d) for _ in range(m)]
            tot, mean_p, drift_p = client_drift_decomposition(grads)
            self.assertEqual(tot, mean_p + drift_p)
            self.assertGreaterEqual(drift_p, 0)
        same = [[F(1), F(2)]] * 3
        self.assertEqual(client_drift_decomposition(same)[2], 0)


class ErrorFeedbackTests(unittest.TestCase):
    @iv_workprec(80)
    def test_residual_stays_in_ball_with_topk(self) -> None:
        rng = random.Random(8)
        for _ in range(40):
            d = rng.randint(1, 6)
            k = rng.randint(1, d)
            grads = [rand_vec(rng, d) for _ in range(30)]
            g_bound = max(sqnorm(g) for g in grads)  # squared bound; use sqrt via interval
            gb = iv.sqrt(iv.mpf(g_bound.numerator) / g_bound.denominator)
            rho = iv.sqrt(1 - iv.mpf(k) / d)
            radius = rho * gb / (1 - rho) if k < d else iv.mpf(0)
            es = error_feedback_run(grads, lambda v, k=k: topk_compress(v, k))
            for e in es:
                en = sqnorm(e)
                self.assertLessEqual(iv.sqrt(iv.mpf(en.numerator) / en.denominator).b, radius.a)
            # contraction hypothesis of the Lean theorem, exactly
            for g in grads[:5]:
                disc, ceil = topk_tail_ratio(g, k)
                self.assertLessEqual(disc, ceil)

    def test_no_compression_gives_zero_residual(self) -> None:
        grads = [[F(1), F(2)], [F(3), F(-1)]]
        es = error_feedback_run(grads, lambda v: tuple(v))
        self.assertTrue(all(all(x == 0 for x in e) for e in es))

    @iv_workprec(80)
    def test_radius_interval_values(self) -> None:
        r = error_feedback_radius_interval(F(3, 4), F(2))  # rho = 1/2: radius = 2
        self.assertLessEqual(r.a, 2)
        self.assertGreaterEqual(r.b, 2)
        self.assertEqual(error_feedback_radius_interval(F(1), F(5)).a, 0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            error_feedback_radius_interval(F(0), F(1))
        with self.assertRaises(ValueError):
            error_feedback_run([], topk_compress)
        with self.assertRaises(ValueError):
            topk_compress([F(1)], 2)
        with self.assertRaises(ValueError):
            randk_outcomes([F(1)], 0)
        with self.assertRaises(ValueError):
            averaged_compression_error([], 1)


class LocalStepTests(unittest.TestCase):
    def test_amgm_minimum_unique_on_grid(self) -> None:
        t, c = F(9), F(4)
        h_star = F(3, 2)  # sqrt(9/4)
        best = t / h_star + c * h_star
        self.assertEqual(best, 12)  # 2 sqrt(c t) = 12
        for k in range(1, 100):
            h = F(k, 20)
            val = t / h + c * h
            self.assertGreaterEqual(val, best)
            if h != h_star:
                self.assertGreater(val, best)

    def test_float_sanity_and_validation(self) -> None:
        h, cost = optimal_local_steps(9.0, 4.0)
        self.assertAlmostEqual(h, 1.5, places=14)
        self.assertAlmostEqual(cost, 12.0, places=14)
        with self.assertRaises(ValueError):
            optimal_local_steps(0.0, 1.0)
        with self.assertRaises(ValueError):
            client_drift_decomposition([])
        with self.assertRaises(ValueError):
            client_drift_decomposition([[F(1)], [F(1), F(2)]])


if __name__ == "__main__":
    unittest.main()
