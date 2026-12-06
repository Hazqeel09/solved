"""Exact unit tests for multi-drug synergy and resistance-escape barriers (Entry 19)."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import mpmath

from solved.drug_resistance import (
    bliss_eff,
    bliss_loewe_crossover_ray,
    bliss_loewe_quadratic_exact,
    broad_spectrum_lse,
    cross_resistance_cert_exact,
    eigen_master_exact,
    hamming_class_master_fraction,
    loewe_eff,
    loewe_effect_isobole,
    lse_objective,
    min_selectivity_ratio,
    peak_field,
    peak_trajectory,
    population_escape_enumerated,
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
        """Float sanity check (non-certificate); the 50-digit gap identity test is the rigorous one."""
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

    def test_loewe_closed_form_matches_isobole_bisection(self) -> None:
        for h in (0.5, 1.0, 2.0, 3.5):
            for a, b in ((0.1, 0.2), (1.0, 1.0), (3.0, 0.5), (0.01, 30.0)):
                self.assertAlmostEqual(loewe_eff(a, b, h), loewe_effect_isobole(a, b, h), places=9)

    @mpmath.workdps(40)
    def test_bliss_minus_loewe_identity_and_hyperbola_at_h2(self) -> None:
        rng = random.Random(9)
        for _ in range(60):
            a, b = (rng.uniform(0.05, 6.0) for _ in range(2))
            h = rng.uniform(0.3, 4.0)
            a_, b_, h_ = mpmath.mpf(a), mpmath.mpf(b), mpmath.mpf(h)
            lhs = (1 - 1 / ((1 + a_**h_) * (1 + b_**h_))) - (1 - 1 / (1 + (a_ + b_) ** h_))
            rhs = (a_**h_ + b_**h_ + (a_ * b_) ** h_ - (a_ + b_) ** h_) / (
                (1 + a_**h_) * (1 + b_**h_) * (1 + (a_ + b_) ** h_)
            )
            self.assertLess(abs(lhs - rhs), mpmath.mpf(10) ** -30)
            if h <= 1.0:
                self.assertGreater(lhs, 0)
        # at h = 2 the sign of Bliss - Loewe is the sign of (ab - 2)
        for a, b in (
            (Fraction(1), Fraction(3)),
            (Fraction(1, 2), Fraction(5)),
            (Fraction(2), Fraction(1)),
        ):
            _, _, d = bliss_loewe_quadratic_exact(a, b)
            self.assertEqual((d > 0) - (d < 0), (a * b > 2) - (a * b < 2))

    def test_population_escape_against_outcome_enumeration(self) -> None:
        for n in range(1, 9):
            for p in (Fraction(0), Fraction(1, 10**3), Fraction(1, 3), Fraction(1)):
                self.assertEqual(population_escape_enumerated(n, p), 1 - (1 - p) ** n)
        mu, rho = Fraction(1, 50), Fraction(1, 4)
        for k in (1, 2, 4):
            cert = cross_resistance_cert_exact(6, k, mu, rho)
            self.assertEqual(cert.pop_esc_orth, population_escape_enumerated(6, mu**k))
            self.assertEqual(cert.pop_esc_cross, population_escape_enumerated(6, cert.p_cross))
            self.assertLessEqual(cert.pop_esc_orth, 6 * mu**k)
            self.assertGreaterEqual(cert.pop_esc_cross, 1 - (1 - rho * mu) ** 6)
        # k = 1, rho = 1: two independent routes to the same escape, 1 - (1 - mu)^2
        cert1 = cross_resistance_cert_exact(1, 1, mu, Fraction(1))
        self.assertEqual(cert1.p_cross, 1 - (1 - mu) ** 2)

    def test_replicator_fixed_points_and_trajectories(self) -> None:
        sigma = Fraction(10)
        for q in (Fraction(9, 10), Fraction(1, 2), Fraction(99, 100)):
            for length in (1, 5, 10, 22, 40):
                qm = q**length
                xs = eigen_master_exact(sigma, q, length)
                if sigma * qm > 1:
                    self.assertEqual(peak_field(sigma, qm, xs), 0)
                    self.assertGreater(peak_field(sigma, qm, xs / 2), 0)
                    self.assertLess(peak_field(sigma, qm, (xs + 1) / 2), 0)
                    # RK4 oracle: trajectories started anywhere in (0, 1] approach x*
                    for x0 in (0.001, 0.5, 1.0):
                        end = peak_trajectory(10.0, float(qm), x0, 400.0 / float(sigma * qm - 1))
                        self.assertAlmostEqual(end, float(xs), places=6)
                else:
                    self.assertEqual(xs, 0)
                    self.assertLess(peak_field(sigma, qm, Fraction(1, 2)), 0)
                    self.assertLess(peak_field(sigma, qm, Fraction(1)), 0)
                    self.assertLess(peak_trajectory(10.0, float(qm), 0.9, 2000.0), 1e-2)
        # boundary sigma Q == 1 exactly: field is -(sigma-1) x^2 < 0 on (0, 1]
        self.assertEqual(peak_field(Fraction(4), Fraction(1, 4), Fraction(1, 2)), Fraction(-3, 4))

    def test_back_mutation_model_dominates_neglect_approximation(self) -> None:
        """Float sanity check: with back-mutation the master fraction is >= the no-back-mutation x*,
        and below threshold it is positive (no sharp transition at finite L)."""
        sigma, q = 10.0, 0.9
        for length in (2, 6, 10, 14):
            x_full = hamming_class_master_fraction(sigma, q, length)
            xs = float(eigen_master_exact(Fraction(10), Fraction(9, 10), length))
            self.assertGreaterEqual(x_full + 1e-9, xs)
        self.assertGreater(hamming_class_master_fraction(sigma, q, 40), 0.0)

    @mpmath.workdps(50)
    def test_lse_gibbs_gap_identity_high_precision(self) -> None:
        """50-digit check: sum q s + KL(q||w)/beta - S = KL(q||q*)/beta for random q."""
        rng = random.Random(23)
        for m in (2, 4):
            w = [mpmath.mpf(rng.randint(1, 9)) for _ in range(m)]
            w = [x / sum(w) for x in w]
            sc = [mpmath.mpf(rng.randint(-30, 30)) / 7 for _ in range(m)]
            beta = mpmath.mpf(rng.randint(1, 20)) / 5
            z = sum(wj * mpmath.exp(-beta * sj) for wj, sj in zip(w, sc))
            qs = [wj * mpmath.exp(-beta * sj) / z for wj, sj in zip(w, sc)]
            s_beta = -mpmath.log(z) / beta
            q = [mpmath.mpf(rng.randint(1, 9)) for _ in range(m)]
            q = [x / sum(q) for x in q]

            def kl(p, r):
                return sum(a * mpmath.log(a / b) for a, b in zip(p, r))

            lhs = sum(a * b for a, b in zip(q, sc)) + kl(q, w) / beta - s_beta
            self.assertLess(abs(lhs - kl(q, qs) / beta), mpmath.mpf(10) ** -40)
            self.assertGreater(lhs, 0)

    def test_lse_minimizer_is_unique_on_random_distributions(self) -> None:
        """Float sanity check on random distributions (non-certificate)."""
        rng = random.Random(17)
        for m in (1, 2, 5):
            raw = [rng.uniform(0.1, 1.0) for _ in range(m)]
            weights = [v / sum(raw) for v in raw]
            scores = [rng.uniform(-3, 3) for _ in range(m)]
            for beta in (0.05, 1.0, 12.0):
                s_lse, qstar = broad_spectrum_lse(weights, scores, beta)
                self.assertAlmostEqual(
                    lse_objective(weights, scores, qstar, beta), s_lse, places=10
                )
                for _ in range(20):
                    r = [rng.uniform(0.05, 1.0) for _ in range(m)]
                    q = [v / sum(r) for v in r]
                    if max(abs(a - b) for a, b in zip(q, qstar, strict=True)) > 1e-6:
                        self.assertGreater(lse_objective(weights, scores, q, beta), s_lse)
        # m = 1: only distribution is q = 1; objective equals the score (to float precision)
        s1, q1 = broad_spectrum_lse([1.0], [2.5], 3.0)
        self.assertAlmostEqual(s1, 2.5, places=14)
        self.assertAlmostEqual(q1[0], 1.0, places=14)
        self.assertEqual(len(q1), 1)

    @mpmath.workdps(30)
    def test_therapeutic_window_against_grid_scan(self) -> None:
        eps, delta = mpmath.mpf("0.1"), mpmath.mpf("0.05")
        for h_eff, h_tox in ((1.0, 1.0), (2.0, 0.7), (0.6, 3.0)):
            ratio_min = ((1 - eps) / eps) ** (1 / mpmath.mpf(h_eff)) * ((1 - delta) / delta) ** (
                1 / mpmath.mpf(h_tox)
            )
            self.assertAlmostEqual(
                float(ratio_min), min_selectivity_ratio(h_eff, h_tox, 0.1, 0.05), places=9
            )
            for factor in (mpmath.mpf("0.95"), mpmath.mpf("1.05")):
                ic_eff = mpmath.mpf(1)
                ic_tox = ratio_min * factor
                feasible = False
                for i in range(-200, 1201):
                    c = mpmath.exp(mpmath.mpf(i) / 200)
                    e_eff = (c / ic_eff) ** h_eff / (1 + (c / ic_eff) ** h_eff)
                    e_tox = (c / ic_tox) ** h_tox / (1 + (c / ic_tox) ** h_tox)
                    if e_eff >= 1 - eps and e_tox <= delta:
                        feasible = True
                        break
                self.assertEqual(feasible, factor > 1)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            peak_trajectory(1.0, 0.5, 0.5, 1.0)
        with self.assertRaises(ValueError):
            hamming_class_master_fraction(10.0, 1.0, 5)
        with self.assertRaises(ValueError):
            population_escape_enumerated(0, Fraction(1, 2))
        with self.assertRaises(ValueError):
            lse_objective([0.5, 0.5], [1.0], [0.5, 0.5], 1.0)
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
