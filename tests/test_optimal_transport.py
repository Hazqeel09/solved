"""Edge-case and exact-oracle tests for optimal transport and score blindness.

Oracles: exact vertex enumeration of the transport LP and of its dual (strong duality holds
exactly, with complementary slackness), exact rational Sinkhorn half-steps, a direct numerical
minimisation of the entropic objective (non-certificate), the mixture score computed from its
definition, and numerical quadrature of the Fisher integrand (non-certificate).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import mpmath

from solved.optimal_transport import (
    entropic_objective_float,
    kantorovich_duality_certificate_exact,
    maximal_overlap_coupling_exact,
    scaled_plan_exact,
    score_mode_blindness_bound,
    sinkhorn_entropic_sandwich_numeric,
    sinkhorn_exact_steps,
    total_variation_exact,
    transport_dual_exact,
    transport_lp_exact,
)


def _random_composition(rng: random.Random, total: int, parts: int) -> list[int]:
    """Random nonnegative integer vector of length `parts` summing to `total`."""
    cuts = sorted(rng.randint(0, total) for _ in range(parts - 1))
    return [b - a for a, b in zip([0, *cuts], [*cuts, total])]


def _random_distribution(rng: random.Random, n: int) -> list[Fraction]:
    parts = _random_composition(rng, 12, n)
    return [Fraction(x, 12) for x in parts]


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

    def test_strong_duality_by_exact_vertex_enumeration(self) -> None:
        # Independent oracle: primal optimum over all basic feasible plans, dual optimum over
        # all dual bases (exact Fractions); they coincide, and complementary slackness holds.
        rng = random.Random(4)
        shapes = [(2, 2), (2, 3), (3, 2), (3, 3), (1, 3), (3, 1), (1, 1)]
        for trial in range(36):
            m, n = shapes[trial % len(shapes)]
            total = rng.randint(1, 8)
            a = _random_composition(rng, total, m)
            b = _random_composition(rng, total, n)
            a = [Fraction(x, 3) for x in a]
            b = [Fraction(x, 3) for x in b]
            cost = [
                [Fraction(rng.randint(-5, 9), rng.randint(1, 3)) for _ in range(n)]
                for _ in range(m)
            ]
            primal, plan = transport_lp_exact(a, b, cost)
            dual, u, v = transport_dual_exact(a, b, cost)
            self.assertEqual(primal, dual, f"trial {trial}: duality gap")
            for i in range(m):
                self.assertEqual(sum(plan[i]), a[i])
                for j in range(n):
                    self.assertLessEqual(u[i] + v[j], cost[i][j])
                    if plan[i][j] > 0:
                        self.assertEqual(u[i] + v[j], cost[i][j])  # complementary slackness
            for j in range(n):
                self.assertEqual(sum(plan[i][j] for i in range(m)), b[j])

    def test_strong_duality_degenerate_cases(self) -> None:
        # zero marginal entries, all-equal costs, negative costs, 1x1
        for a, b, cost in [
            ([Fraction(0), Fraction(1)], [Fraction(1, 2), Fraction(1, 2)], [[1, 2], [3, 4]]),
            ([Fraction(1), Fraction(1)], [Fraction(2)], [[5], [7]]),
            ([Fraction(1, 2)] * 2, [Fraction(1, 2)] * 2, [[3, 3], [3, 3]]),
            ([Fraction(1, 2)] * 2, [Fraction(1, 4), Fraction(3, 4)], [[-2, 1], [4, -7]]),
            ([Fraction(2)], [Fraction(2)], [[-3]]),
        ]:
            primal, _ = transport_lp_exact(a, b, cost)
            dual, _, _ = transport_dual_exact(a, b, cost)
            self.assertEqual(primal, dual)
        # known value: 2 x 2 cost [[0,1],[1,0]], a = (1/2,1/2), b = (1/3,2/3): OT = 1/6
        primal, _ = transport_lp_exact(
            [Fraction(1, 2)] * 2, [Fraction(1, 3), Fraction(2, 3)], [[0, 1], [1, 0]]
        )
        self.assertEqual(primal, Fraction(1, 6))
        with self.assertRaises(ValueError):
            transport_lp_exact([Fraction(1)], [Fraction(2)], [[0]])  # unequal mass
        with self.assertRaises(ValueError):
            transport_dual_exact([Fraction(-1), Fraction(2)], [Fraction(1)], [[0], [0]])

    def test_w1_tv_sandwich_against_exact_lp(self) -> None:
        rng = random.Random(6)
        for _ in range(25):
            n = rng.randint(2, 3)
            a = _random_distribution(rng, n)
            b = _random_distribution(rng, n)
            d = [[Fraction(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    d[i][j] = d[j][i] = Fraction(rng.randint(1, 6))
            off = [d[i][j] for i in range(n) for j in range(n) if i != j]
            dmin, dmax = min(off), max(off)
            tv = total_variation_exact(a, b)
            w1, _ = transport_lp_exact(a, b, d)
            pi = maximal_overlap_coupling_exact(a, b)
            overlap_cost = sum(pi[i][j] * d[i][j] for i in range(n) for j in range(n))
            self.assertLessEqual(dmin * tv, w1)
            self.assertLessEqual(w1, overlap_cost)
            self.assertLessEqual(overlap_cost, dmax * tv)
        # tight: two-point space, unit metric: W1 = TV exactly
        w1, _ = transport_lp_exact(
            [Fraction(1, 5), Fraction(4, 5)], [Fraction(1, 2)] * 2, [[0, 1], [1, 0]]
        )
        self.assertEqual(
            w1, total_variation_exact([Fraction(1, 5), Fraction(4, 5)], [Fraction(1, 2)] * 2)
        )

    def test_sinkhorn_half_steps_enforce_marginals_exactly(self) -> None:
        kernel = [
            [Fraction(1), Fraction(1, 3), Fraction(1, 5)],
            [Fraction(1, 2), Fraction(1), Fraction(1, 7)],
        ]
        a = [Fraction(1, 3), Fraction(2, 3)]
        b = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        prev = None
        for steps in range(1, 7):
            u, v = sinkhorn_exact_steps(kernel, a, b, steps)
            plan = scaled_plan_exact(kernel, u, v)
            for i in range(2):
                self.assertEqual(sum(plan[i]), a[i])  # row half-step last: rows exact
            err = max(abs(sum(plan[i][j] for i in range(2)) - b[j]) for j in range(3))
            if prev is not None:
                self.assertLessEqual(err, prev)
            prev = err
        self.assertLess(float(prev), 1e-4)  # non-certificate: iteration is converging
        with self.assertRaises(ValueError):
            sinkhorn_exact_steps([[Fraction(0)]], [Fraction(1)], [Fraction(1)], 1)
        with self.assertRaises(ValueError):
            sinkhorn_exact_steps(kernel, a, b, -1)

    def test_sinkhorn_fixed_point_matches_direct_entropic_minimiser(self) -> None:
        # Non-certificate numerical oracle: minimise F_eps over the 1-parameter family of 2x2
        # couplings directly (ternary search) and compare with the converged Sinkhorn plan.
        eps = 0.5
        a, b = [0.5, 0.5], [0.25, 0.75]
        cost = [[0.0, 2.0], [2.0, 0.0]]
        kernel = [[Fraction(math.exp(-c / eps)) for c in row] for row in cost]
        u, v = sinkhorn_exact_steps(kernel, [Fraction(x) for x in a], [Fraction(x) for x in b], 30)
        plan = [[float(x) for x in row] for row in scaled_plan_exact(kernel, u, v)]

        def f_of_t(t: float) -> float:
            p = [[t, a[0] - t], [b[0] - t, a[1] - b[0] + t]]
            return entropic_objective_float(p, cost, a, b, eps)

        lo, hi = 0.0, 0.25
        for _ in range(200):
            m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            if f_of_t(m1) < f_of_t(m2):
                hi = m2
            else:
                lo = m1
        self.assertAlmostEqual(plan[0][0], (lo + hi) / 2, places=6)
        # Gibbs form: the cross-ratio of the plan equals that of the kernel
        k = [[float(x) for x in row] for row in kernel]
        lhs = plan[0][0] * plan[1][1] * k[0][1] * k[1][0]
        rhs = plan[0][1] * plan[1][0] * k[0][0] * k[1][1]
        self.assertAlmostEqual(lhs / rhs, 1.0, places=9)
        # Sinkhorn plan beats the independent coupling for the entropic objective? No: both are
        # feasible, the plan is the minimiser, so its objective is no larger.
        indep = [[x * y for y in b] for x in a]
        self.assertLessEqual(
            entropic_objective_float(plan, cost, a, b, eps),
            entropic_objective_float(indep, cost, a, b, eps) + 1e-12,
        )

    def test_score_difference_identity_against_direct_score(self) -> None:
        # Independent derivation: score of the mixture from its definition, at 50 digits.
        with mpmath.workdps(50):
            for w, wp, mu, x in [
                (0.2, 0.8, 2.0, 0.3),
                (0.5, 0.1, 3.0, -1.2),
                (0.9, 0.05, 1.0, 2.5),
            ]:
                w, wp, mu, x = (mpmath.mpf(t) for t in (w, wp, mu, x))

                def phi(z):
                    return mpmath.exp(-z * z / 2) / mpmath.sqrt(2 * mpmath.pi)

                def score(wt):
                    p = wt * phi(x + mu) + (1 - wt) * phi(x - mu)
                    return -x - mu * (wt * phi(x + mu) - (1 - wt) * phi(x - mu)) / p

                a_val = (1 - w) * mpmath.exp(mu * x) + w * mpmath.exp(-mu * x)
                a_pr = (1 - wp) * mpmath.exp(mu * x) + wp * mpmath.exp(-mu * x)
                self.assertLess(
                    abs(score(w) - score(wp) - 2 * mu * (wp - w) / (a_val * a_pr)),
                    mpmath.mpf(10) ** -40,
                )

    def test_fisher_integral_below_ceiling_by_quadrature(self) -> None:
        # Non-certificate: numerical quadrature of the Fisher integrand vs the claimed ceiling.
        with mpmath.workdps(25):
            for w, wp in [(0.2, 0.8), (0.5, 0.1)]:
                for mu in (1.0, 2.0, 4.0):
                    mu_m = mpmath.mpf(mu)

                    def integrand(x, w=mpmath.mpf(w), wp=mpmath.mpf(wp), mu_m=mu_m):
                        a_val = (1 - w) * mpmath.exp(mu_m * x) + w * mpmath.exp(-mu_m * x)
                        a_pr = (1 - wp) * mpmath.exp(mu_m * x) + wp * mpmath.exp(-mu_m * x)
                        phi = mpmath.exp(-x * x / 2) / mpmath.sqrt(2 * mpmath.pi)
                        p_w = phi * mpmath.exp(-mu_m * mu_m / 2) * a_val
                        return p_w * (2 * mu_m * (wp - w) / (a_val * a_pr)) ** 2

                    val = mpmath.quad(integrand, [-mpmath.inf, -mu_m, 0, mu_m, mpmath.inf])
                    _, _, ceiling = score_mode_blindness_bound(w, wp, mu, 0.0)
                    self.assertLessEqual(float(val), ceiling * (1 + 1e-9))

    def test_score_blindness_equal_weights_and_boundary(self) -> None:
        integrand, env, ceiling = score_mode_blindness_bound(0.3, 0.3, 2.0, 0.7)
        self.assertEqual(integrand, 0.0)
        self.assertEqual(ceiling, 0.0)
        self.assertGreaterEqual(env, 0.0)
        with self.assertRaises(ValueError):
            score_mode_blindness_bound(0.5, 1.0, 2.0, 0.0)

    def test_kantorovich_certificate_edge_cases(self) -> None:
        # equal duality gap zero iff complementary slackness: weak duality never violated
        a = [Fraction(1, 2), Fraction(1, 2)]
        b = [Fraction(1, 2), Fraction(1, 2)]
        cost = [[0, 3], [3, 0]]
        pi = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]]
        cert = kantorovich_duality_certificate_exact(a, b, cost, pi, [0, 0], [0, 0])
        self.assertEqual(cert.duality_gap, 0)
        self.assertTrue(cert.complementary_slackness_holds)
        # infeasible dual potentials are rejected
        with self.assertRaises(ValueError):
            kantorovich_duality_certificate_exact(a, b, cost, pi, [2, 0], [2, 0])
        # wrong marginals are rejected
        with self.assertRaises(ValueError):
            kantorovich_duality_certificate_exact(
                a,
                b,
                cost,
                [[Fraction(1, 2), Fraction(1, 2)], [Fraction(0), Fraction(1, 2)]],
                [0, 0],
                [0, 0],
            )


if __name__ == "__main__":
    unittest.main()
