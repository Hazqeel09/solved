"""Edge-case and exact-oracle tests for optimal transport and score blindness."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.optimal_transport import (
    kantorovich_duality_certificate_exact,
    maximal_overlap_coupling_exact,
    score_mode_blindness_bound,
    sinkhorn_entropic_sandwich_numeric,
    total_variation_exact,
)


class OptimalTransportTests(unittest.TestCase):
    def test_kantorovich_duality_and_complementary_slackness(self) -> None:
        a = [Fraction(1, 2), Fraction(1, 2)]
        b = [Fraction(1, 3), Fraction(2, 3)]
        cost = [[0, 1], [1, 0]]
        # Optimal coupling: pi = [[1/3, 1/6], [0, 1/2]], cost = 1/6
        pi_opt = [[Fraction(1, 3), Fraction(1, 6)], [Fraction(0), Fraction(1, 2)]]
        # Optimal dual potentials: u = [0, -1], v = [0, 1] -> dual = 0 - 1/2 + 0 + 2/3 = 1/6
        cert_opt = kantorovich_duality_certificate_exact(a, b, cost, pi_opt, [0, -1], [0, 1])
        self.assertEqual(cert_opt.primal_cost, Fraction(1, 6))
        self.assertEqual(cert_opt.dual_value, Fraction(1, 6))
        self.assertEqual(cert_opt.duality_gap, Fraction(0))
        self.assertTrue(cert_opt.complementary_slackness_holds)
        # Suboptimal independent coupling has strict positive gap & violates CS
        pi_indep = [[Fraction(1, 6), Fraction(1, 3)], [Fraction(1, 6), Fraction(1, 3)]]
        cert_sub = kantorovich_duality_certificate_exact(a, b, cost, pi_indep, [0, -1], [0, 1])
        self.assertGreater(cert_sub.duality_gap, 0)
        self.assertFalse(cert_sub.complementary_slackness_holds)

    def test_sinkhorn_entropic_sandwich(self) -> None:
        a = [0.5, 0.5]
        b = [0.25, 0.75]
        cost = [[0.0, 2.0], [2.0, 0.0]]
        # Independent coupling has I(pi) = 0
        pi_indep = [[ai * bj for bj in b] for ai in a]
        raw_i, ent_i, hi_i, mi_i = sinkhorn_entropic_sandwich_numeric(a, b, cost, pi_indep, 0.5)
        self.assertAlmostEqual(mi_i, 0.0, places=12)
        self.assertAlmostEqual(ent_i, raw_i, places=12)
        self.assertLessEqual(ent_i, hi_i)
        # Correlated optimal coupling satisfies raw <= ent <= raw + eps * min(H(a), H(b))
        pi_opt = [[0.25, 0.25], [0.0, 0.5]]
        raw_o, ent_o, hi_o, mi_o = sinkhorn_entropic_sandwich_numeric(a, b, cost, pi_opt, 0.5)
        self.assertGreaterEqual(mi_o, 0.0)
        self.assertLessEqual(raw_o, ent_o)
        self.assertLessEqual(ent_o, hi_o + 1e-12)

    def test_wasserstein_tv_sandwich_and_maximal_overlap_coupling(self) -> None:
        a = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        b = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
        tv = total_variation_exact(a, b)
        self.assertEqual(tv, Fraction(1, 4))
        # Metric with d_min = 2, D_max = 5
        d = [[0, 2, 5], [2, 0, 3], [5, 3, 0]]
        pi = maximal_overlap_coupling_exact(a, b)
        # Verify exact marginals and sandwich 2*TV <= W <= 5*TV
        for i in range(3):
            self.assertEqual(sum(pi[i]), a[i])
        for j in range(3):
            self.assertEqual(sum(pi[i][j] for i in range(3)), b[j])
        w_cost = sum(pi[i][j] * d[i][j] for i in range(3) for j in range(3))
        self.assertGreaterEqual(w_cost, 2 * tv)
        self.assertLessEqual(w_cost, 5 * tv)
        # Zero TV case
        pi_same = maximal_overlap_coupling_exact(a, a)
        self.assertEqual(sum(pi_same[i][j] * d[i][j] for i in range(3) for j in range(3)), 0)

    def test_score_mode_blindness_exponential_collapse(self) -> None:
        # Weights w = 0.2 vs w' = 0.8 (huge weight gap |w - w'| = 0.6), increasing separation mu
        prev_ceil = float("inf")
        for mu in (2.0, 4.0, 6.0, 8.0):
            for x in (-mu, -1.0, 0.0, 1.0, mu):
                integrand, env, total_ceil = score_mode_blindness_bound(0.2, 0.8, mu, x)
                self.assertLessEqual(integrand, env + 1e-15)
            _, _, total_ceil = score_mode_blindness_bound(0.2, 0.8, mu, 0.0)
            self.assertLess(total_ceil, prev_ceil)
            prev_ceil = total_ceil
        # At mu = 8, Fisher divergence ceiling is < 1e-11 despite |w - w'| = 0.6!
        self.assertLess(prev_ceil, 1e-11)
        self.assertTrue(math.isfinite(prev_ceil))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            kantorovich_duality_certificate_exact([1], [1], [[0]], [[1]], [1], [1])
        with self.assertRaises(ValueError):
            total_variation_exact([Fraction(1, 2)], [Fraction(1, 2)])
        with self.assertRaises(ValueError):
            score_mode_blindness_bound(0.0, 0.5, 2.0, 0.0)


if __name__ == "__main__":
    unittest.main()
