"""Exact and randomized unit tests for ``solved.goodhart_bounds``.

Uses only Python stdlib ``unittest.TestCase`` (no external test runner required).
"""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved import goodhart_bounds as gb


class GibbsAndDivergenceTests(unittest.TestCase):
    def test_gibbs_variational_identity_and_uniqueness(self):
        """Theorem 1(1): exact free-energy identity holds across random distributions and betas."""
        rng = random.Random(101)
        for _ in range(50):
            n = rng.randint(2, 7)
            raw_p = [rng.uniform(0.1, 3.0) for _ in range(n)]
            p = [v / sum(raw_p) for v in raw_p]
            raw_q = [rng.uniform(0.0, 3.0) for _ in range(n)]
            if sum(raw_q) == 0.0:
                raw_q[0] = 1.0
            q = [v / sum(raw_q) for v in raw_q]
            g = [rng.uniform(-4.0, 4.0) for _ in range(n)]
            beta = rng.uniform(0.05, 5.0)

            pb = gb.gibbs_tilt(p, g, beta)
            lhs = gb.mean_float(q, g) - gb.kl_divergence(q, p) / beta
            rhs = (gb.gibbs_cgf(p, g, beta) - gb.kl_divergence(q, pb)) / beta
            self.assertAlmostEqual(lhs, rhs, places=11)
            self.assertLessEqual(lhs, gb.gibbs_cgf(p, g, beta) / beta + 1e-12)

            # Exact attainment at q = P_beta
            lhs_opt = gb.mean_float(pb, g) - gb.kl_divergence(pb, p) / beta
            self.assertAlmostEqual(lhs_opt, gb.gibbs_cgf(p, g, beta) / beta, places=11)

    def test_gibbs_fluctuation_dissipation_numerical_derivatives(self):
        """Theorem 1(2): central finite differences match exact Cov and Var formulas."""
        p = [0.2, 0.3, 0.15, 0.35]
        g = [-1.5, 0.2, 1.8, 0.5]
        u = [0.4, 2.0, -0.7, 1.1]
        h = 1e-6
        for beta in (-1.0, 0.0, 0.7, 2.3):
            pb = gb.gibbs_tilt(p, g, beta)
            d_cgf = (gb.gibbs_cgf(p, g, beta + h) - gb.gibbs_cgf(p, g, beta - h)) / (2 * h)
            self.assertAlmostEqual(d_cgf, gb.mean_float(pb, g), places=7)

            d_u = (
                gb.mean_float(gb.gibbs_tilt(p, g, beta + h), u)
                - gb.mean_float(gb.gibbs_tilt(p, g, beta - h), u)
            ) / (2 * h)
            self.assertAlmostEqual(d_u, gb.cov_float(pb, u, g), places=7)

            d_kl = (
                gb.kl_divergence(gb.gibbs_tilt(p, g, beta + h), p)
                - gb.kl_divergence(gb.gibbs_tilt(p, g, beta - h), p)
            ) / (2 * h)
            self.assertAlmostEqual(d_kl, beta * gb.cov_float(pb, g, g), places=7)


class GoodhartHierarchyAndRescueTests(unittest.TestCase):
    def test_exact_chi2_ess_rescue_and_extremal_attainment(self):
        """Theorem 2(3)-(4): exact rational χ²/ESS identity, rescue bound, and attainment."""
        rng = random.Random(202)
        for _ in range(40):
            n = rng.randint(2, 6)
            p_num = [rng.randint(1, 10) for _ in range(n)]
            q_num = [rng.randint(0, 10) for _ in range(n)]
            if sum(q_num) == 0:
                q_num[0] = 1
            p = [Fraction(v, sum(p_num)) for v in p_num]
            q = [Fraction(v, sum(q_num)) for v in q_num]

            chi2 = gb.exact_chi2_divergence(q, p)
            ess_rel = gb.exact_relative_ess(q, p)
            self.assertEqual(chi2, Fraction(1) / ess_rel - 1)

            # Divergence hierarchy: 0 <= KL <= D_2 = ln(1 + chi2) <= chi2
            pf = [float(v) for v in p]
            qf = [float(v) for v in q]
            kl = gb.kl_divergence(qf, pf)
            d2 = gb.renyi_divergence(2.0, qf, pf)
            self.assertGreaterEqual(kl, -1e-14)
            self.assertLessEqual(kl, d2 + 1e-12)
            self.assertAlmostEqual(d2, math.log1p(float(chi2)), places=12)
            self.assertLessEqual(d2, float(chi2) + 1e-12)

            # Random error satisfies χ² rescue bound
            eps = [Fraction(rng.randint(-15, 15), rng.randint(1, 5)) for _ in range(n)]
            gap = abs(gb.exact_mean(q, eps) - gb.exact_mean(p, eps))
            var_eps = gb.exact_variance(p, eps)
            self.assertLessEqual(gap * gap, var_eps * chi2)

            # Extremal error attains exact rational equality
            eps_star = gb.exact_chi2_extremal_error(q, p)
            self.assertEqual(gb.exact_mean(p, eps_star), Fraction(0))
            self.assertEqual(gb.exact_variance(p, eps_star), chi2)
            self.assertEqual(gb.exact_mean(q, eps_star) - gb.exact_mean(p, eps_star), chi2)

    def test_bounded_kl_and_renyi_lq_bounds(self):
        """Theorems 2(1) and 2(5): Bernoulli-KL (data-processing) bound and general Rényi-r L^s bound."""
        rng = random.Random(303)
        for _ in range(50):
            n = rng.randint(2, 6)
            raw_p = [rng.uniform(0.1, 2.0) for _ in range(n)]
            p = [v / sum(raw_p) for v in raw_p]
            raw_q = [rng.uniform(0.0, 2.0) for _ in range(n)]
            q = [v / sum(raw_q) for v in raw_q]
            a, b = -2.0, 3.0
            eps = [rng.uniform(a + 0.05, b - 0.05) for _ in range(n)]

            kl = gb.kl_divergence(q, p)
            mq = gb.mean_float(q, eps)
            mp = gb.mean_float(p, eps)
            bern_kl = gb.binary_kl((mq - a) / (b - a), (mp - a) / (b - a))
            self.assertLessEqual(bern_kl, kl + 1e-12)
            self.assertLessEqual(abs(mq - mp), (b - a) * math.sqrt(kl / 2.0) + 1e-12)

            for r in (1.5, 2.0, 3.0, 5.0):
                s = r / (r - 1.0)
                lq_norm = sum(pi * (abs(ei) ** s) for pi, ei in zip(p, eps)) ** (1.0 / s)
                dr = gb.renyi_divergence(r, q, p)
                self.assertLessEqual(abs(mq), lq_norm * math.exp(dr / s) + 1e-11)

    def test_two_point_variance_separation_witness(self):
        """Result 8 (two-point KL-versus-variance separation): fixed KL, unbounded E_q[eps]."""
        for kl_budget, sigma, target in [
            (0.5, 1.0, 10.0),
            (0.05, 1.0, 50.0),
            (0.01, 0.25, 100.0),
            (2.0, 3.0, 1000.0),
        ]:
            p, q, eps = gb.two_point_variance_separation_witness(kl_budget, sigma, target)
            self.assertAlmostEqual(sum(p), 1.0, places=15)
            self.assertAlmostEqual(sum(q), 1.0, places=15)
            self.assertAlmostEqual(gb.mean_float(p, eps), 0.0, places=11)
            var_p = sum(pi * (ei**2) for pi, ei in zip(p, eps))
            self.assertAlmostEqual(var_p, sigma**2, delta=1e-9 * sigma**2)
            kl = gb.kl_divergence(q, p)
            self.assertLessEqual(kl, kl_budget + 1e-12)
            damage = gb.mean_float(q, eps)
            self.assertGreaterEqual(damage, target)
            # Exact detection by chi2
            chi2 = sum(pi * (qi / pi - 1.0) ** 2 for qi, pi in zip(q, p))
            self.assertAlmostEqual(damage, sigma * math.sqrt(chi2), delta=1e-9 * damage)


class PhaseTransitionConsensusAndCVaRTests(unittest.TestCase):
    def test_non_gaussian_goodhart_phase_transition(self):
        """Theorem 3: interior zero-covariance peak and collapse below baseline."""
        p = [0.60, 0.35, 0.05]
        g = [0.0, 1.0, 2.0]
        u = [0.0, 1.0, -2.0]
        base_u = gb.mean_float(p, u)
        self.assertGreater(gb.cov_float(p, u, g), 0.0)
        self.assertLess(u[2], base_u)

        beta_star, u_star, kl_star = gb.find_goodhart_peak(p, g, u)
        self.assertGreater(beta_star, 0.0)
        self.assertGreater(u_star, base_u)
        self.assertGreater(kl_star, 0.0)
        self.assertAlmostEqual(gb.cov_float(gb.gibbs_tilt(p, g, beta_star), u, g), 0.0, places=9)
        self.assertAlmostEqual(beta_star, 0.1490, places=4)
        self.assertAlmostEqual(u_star, 0.2529, places=4)

        # Collapse well below baseline at high beta
        u_high = gb.mean_float(gb.gibbs_tilt(p, g, 10.0), u)
        self.assertLess(u_high, base_u)
        self.assertAlmostEqual(u_high, -2.0, places=2)

    def test_multi_proxy_consensus_and_echo_chamber_floor(self):
        """Theorem 4: exact quadratic form, uniform optimality, and irreducible echo-chamber floor."""
        p = [Fraction(1, 4)] * 4
        # 3 equicorrelated errors with Var = 1, pairwise Cov = 1/3 (rho = 1/3)
        # Construct via common component + orthogonal components on 4-point Hadamard basis:
        # e_k = c0 * h0 + c1 * h_k? Better: verify general covariance identity directly on 3 errors
        errors = [
            [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)],
            [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
            [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)],
        ]
        # These 3 Rademacher variables are exact Var=1, pairwise Cov=0 (rho=0)!
        weights = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
        v_quad = gb.exact_consensus_variance(p, errors, weights)
        ebar = [sum(w * err[i] for w, err in zip(weights, errors)) for i in range(4)]
        self.assertEqual(v_quad, gb.exact_variance(p, ebar))
        uniform_v, echo_floor = gb.exact_equicorrelated_variance_floor(3, 1, 0)
        self.assertEqual(uniform_v, Fraction(1, 3))
        self.assertEqual(echo_floor, Fraction(0))
        self.assertGreaterEqual(v_quad, uniform_v)

        # Equicorrelated rho = 4/5 echo chamber
        u_var_32, floor_80 = gb.exact_equicorrelated_variance_floor(32, 1, Fraction(4, 5))
        self.assertEqual(floor_80, Fraction(4, 5))
        self.assertGreater(u_var_32, floor_80)
        self.assertAlmostEqual(math.sqrt(float(u_var_32)), 0.8979, places=4)

    def test_cvar_top_alpha_conditional_simultaneous_attainment(self):
        """Theorem 5: exact conditional event q_E attains KL = ln(1/a) and χ² = 1/a - 1."""
        p = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)]
        for event in ({0}, {0, 1}, {1, 2}, {0, 1, 2}):
            q_e, alpha = gb.exact_conditional_pmf(p, event)
            self.assertEqual(gb.exact_chi2_divergence(q_e, p), Fraction(1) / alpha - 1)
            self.assertEqual(gb.exact_relative_ess(q_e, p), alpha)
            kl = gb.kl_divergence([float(v) for v in q_e], [float(v) for v in p])
            self.assertAlmostEqual(kl, math.log(1.0 / float(alpha)), places=13)


class ValidationEdgeCasesTests(unittest.TestCase):
    def test_invalid_inputs_raise_value_error(self):
        with self.assertRaises(ValueError):
            gb.exact_mean([], [])
        with self.assertRaises(ValueError):
            gb.exact_mean([Fraction(1, 2), Fraction(1, 3)], [1, 2])
        with self.assertRaises(ValueError):
            gb.exact_chi2_divergence([1, 0], [0, 1])
        with self.assertRaises(ValueError):
            gb.renyi_divergence(1.0, [0.5, 0.5], [0.5, 0.5])
        with self.assertRaises(ValueError):
            gb.two_point_variance_separation_witness(0.0, 1.0, 10.0)
        with self.assertRaises(ValueError):
            gb.exact_equicorrelated_variance_floor(3, 1, Fraction(-2, 3))
        with self.assertRaises(ValueError):
            gb.exact_conditional_pmf([Fraction(1, 2), Fraction(1, 2)], set())
        with self.assertRaises(ValueError):
            gb.find_goodhart_peak([0.5, 0.5], [0.0, 1.0], [1.0, 0.0])


class BruteForceOracleTests(unittest.TestCase):
    """Oracles built from first principles on small finite spaces."""

    def test_equicorrelated_variance_and_unique_minimizer_by_enumeration(self) -> None:
        # eps_k = Z0 + Z_k with independent Rademacher Z's: sigma^2 = 2, rho = 1/2, K = 3.
        K = 3
        points = list(itertools.product((-1, 1), repeat=K + 1))
        p = [Fraction(1, len(points))] * len(points)
        eps = [[x[0] + x[k + 1] for x in points] for k in range(K)]
        sigma2, rho = Fraction(2), Fraction(1, 2)
        grid = [Fraction(a, 6) for a in range(-6, 13)]
        best = None
        minimizers = []
        for w0 in grid:
            for w1 in grid:
                w2 = 1 - w0 - w1
                w = (w0, w1, w2)
                var = gb.exact_variance(
                    p, [sum(w[k] * eps[k][i] for k in range(K)) for i in range(len(points))]
                )
                self.assertEqual(var, sigma2 * (rho + (1 - rho) * sum(x * x for x in w)))
                if best is None or var < best:
                    best, minimizers = var, [w]
                elif var == best:
                    minimizers.append(w)
        self.assertEqual(best, sigma2 * (rho + (1 - rho) / K))
        self.assertEqual(minimizers, [(Fraction(1, 3),) * 3])
        self.assertGreaterEqual(best, rho * sigma2)

    def test_top_alpha_events_attain_both_divergences(self) -> None:
        p = [Fraction(1, 8), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)]
        seen = 0
        for mask in range(1, 1 << len(p)):
            a = sum((p[i] for i in range(len(p)) if mask >> i & 1), Fraction(0))
            q = [p[i] / a if mask >> i & 1 else Fraction(0) for i in range(len(p))]
            chi2 = gb.exact_chi2_divergence(q, p)
            self.assertEqual(chi2, 1 / a - 1)
            kl = sum(qi * math.log(float(qi / pi)) for qi, pi in zip(q, p) if qi > 0)
            self.assertAlmostEqual(kl, math.log(float(1 / a)), delta=1e-12)  # float sanity
            seen += 1
        self.assertEqual(seen, 15)

    def test_chi2_rescue_by_exhaustive_search_over_integer_errors(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
        q = [Fraction(1, 6), Fraction(1, 6), Fraction(2, 3)]
        chi2 = gb.exact_chi2_divergence(q, p)
        worst = Fraction(0)
        for e in itertools.product(range(-4, 5), repeat=3):
            gap = abs(gb.exact_mean(q, e) - gb.exact_mean(p, e))
            var = gb.exact_variance(p, e)
            self.assertLessEqual(gap * gap, var * chi2)
            worst = max(worst, gap * gap)
        # extremal error attains equality
        es = gb.exact_chi2_extremal_error(q, p)
        gap = gb.exact_mean(q, es) - gb.exact_mean(p, es)
        self.assertEqual(gap * gap, gb.exact_variance(p, es) * chi2)


if __name__ == "__main__":
    unittest.main()
