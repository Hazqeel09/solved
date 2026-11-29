"""Exact unit tests for multi-drug synergy and resistance-escape barriers (Entry 19)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.drug_resistance import (
    bliss_eff,
    bliss_loewe_crossover_ray,
    bliss_loewe_quadratic_exact,
    broad_spectrum_lse,
    cross_resistance_cert_exact,
    eigen_master_exact,
    loewe_eff,
    min_selectivity_ratio,
)


class DrugResistanceTests(unittest.TestCase):
    def test_bliss_loewe_global_phase_diagram_and_hyperbola(self) -> None:
        # Sub-linear and Michaelis-Menten h <= 1: Bliss strictly exceeds Loewe everywhere
        for h in [0.5, 0.75, 1.0]:
            for a, b in [(0.1, 0.2), (1.0, 1.0), (3.0, 0.5)]:
                self.assertGreater(bliss_eff(a, b, h), loewe_eff(a, b, h))

        # Cooperative h > 1: exact crossover along every dose ratio ray (lam, lam * t)
        for h in [1.5, 2.0, 3.0]:
            for t in [0.5, 1.0, 2.5]:
                lam_star = bliss_loewe_crossover_ray(t, h)
                self.assertAlmostEqual(
                    bliss_eff(lam_star, lam_star * t, h),
                    loewe_eff(lam_star, lam_star * t, h),
                    places=14,
                )
                self.assertLess(
                    bliss_eff(0.5 * lam_star, 0.5 * lam_star * t, h),
                    loewe_eff(0.5 * lam_star, 0.5 * lam_star * t, h),
                )
                self.assertGreater(
                    bliss_eff(1.5 * lam_star, 1.5 * lam_star * t, h),
                    loewe_eff(1.5 * lam_star, 1.5 * lam_star * t, h),
                )

        # Exact rational h = 2 hyperbola a * b = 2
        _, _, diff_eq = bliss_loewe_quadratic_exact(Fraction(4, 3), Fraction(3, 2))
        self.assertEqual(diff_eq, Fraction(0))
        _, _, diff_lo = bliss_loewe_quadratic_exact(Fraction(1), Fraction(1))
        self.assertLess(diff_lo, 0)
        _, _, diff_hi = bliss_loewe_quadratic_exact(Fraction(2), Fraction(2))
        self.assertGreater(diff_hi, 0)

    def test_cross_resistance_collapse_vs_orthogonal_barrier(self) -> None:
        cert = cross_resistance_cert_exact(n_pop=20, k=3, mu=Fraction(1, 100), rho=Fraction(1, 10))
        # Orthogonal: P_esc <= N * mu^k = 20 / 10^6
        self.assertLessEqual(cert.pop_esc_orth, Fraction(20, 10**6))
        # Cross-resistance lower floor independent of k: >= 1 - (1 - rho*mu)^N >= 1 - exp(-N*rho*mu)
        floor_exact = 1 - (1 - Fraction(1, 1000)) ** 20
        self.assertGreaterEqual(cert.pop_esc_cross, floor_exact)
        self.assertGreaterEqual(float(floor_exact), 1.0 - math.exp(-20.0 / 1000.0))
        # Amplification >= rho / mu^(k-1) = 0.1 / 10^-4 = 1000x
        self.assertGreaterEqual(cert.amplification_ratio, Fraction(1000))

    def test_eigen_error_threshold_phase_transition(self) -> None:
        # sigma = 10, q = 9/10 -> L_crit = ln(10) / ln(10/9) ≈ 21.854
        sigma = Fraction(10)
        q = Fraction(9, 10)
        x_surv = eigen_master_exact(sigma, q, 10)
        self.assertGreater(x_surv, 0)
        self.assertLess(x_surv, 1)
        # Exact replicator fixed-point equation: sigma * q^L * x0 = (1 + (sigma - 1) * x0) * x0
        self.assertEqual(sigma * (q**10) * x_surv, (1 + (sigma - 1) * x_surv) * x_surv)
        # Above threshold L = 22: complete error catastrophe x0 = 0
        self.assertEqual(eigen_master_exact(sigma, q, 22), Fraction(0))

    def test_broad_spectrum_lse_sandwich_and_kl_duality(self) -> None:
        weights = [0.4, 0.3, 0.2, 0.1]
        scores = [8.5, 7.2, 6.0, 9.1]  # worst serotype is index 2 (score 6.0, w = 0.2)
        beta = 2.0
        s_lse, qstar = broad_spectrum_lse(weights, scores, beta)
        s_min = min(scores)
        s_mean = sum(w * s for w, s in zip(weights, scores, strict=True))
        self.assertGreaterEqual(s_lse, s_min)
        self.assertLessEqual(s_lse, s_mean)
        self.assertLessEqual(s_lse, s_min + math.log(1.0 / 0.2) / beta)
        # Exact attainment of KL duality at qstar
        kl_star = sum(q * math.log(q / w) for q, w in zip(qstar, weights, strict=True))
        mean_star = sum(q * s for q, s in zip(qstar, scores, strict=True))
        self.assertAlmostEqual(s_lse, mean_star + kl_star / beta, places=14)
        # Any other distribution q strictly exceeds S_beta(s)
        q_alt = [0.25, 0.25, 0.25, 0.25]
        kl_alt = sum(q * math.log(q / w) for q, w in zip(q_alt, weights, strict=True))
        mean_alt = sum(q * s for q, s in zip(q_alt, scores, strict=True))
        self.assertLess(s_lse, mean_alt + kl_alt / beta)

    def test_therapeutic_window_hill_selectivity_law(self) -> None:
        # 90% efficacy (eps=0.1) and <=10% toxicity (delta=0.1):
        # h = 1 -> 81x, h = 0.5 -> 6561x, h = 2 -> 9x
        self.assertAlmostEqual(min_selectivity_ratio(1.0, 1.0, 0.1, 0.1), 81.0, places=12)
        self.assertAlmostEqual(min_selectivity_ratio(0.5, 0.5, 0.1, 0.1), 6561.0, places=10)
        self.assertAlmostEqual(min_selectivity_ratio(2.0, 2.0, 0.1, 0.1), 9.0, places=12)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            bliss_loewe_crossover_ray(1.0, 1.0)
        with self.assertRaises(ValueError):
            cross_resistance_cert_exact(0, 2, Fraction(1, 10), Fraction(1, 2))
        with self.assertRaises(ValueError):
            eigen_master_exact(Fraction(1), Fraction(1, 2), 5)
        with self.assertRaises(ValueError):
            broad_spectrum_lse([0.5, 0.4], [1.0, 2.0], 1.0)
        with self.assertRaises(ValueError):
            min_selectivity_ratio(0.0, 1.0, 0.1, 0.1)


if __name__ == "__main__":
    unittest.main()
