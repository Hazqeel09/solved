"""Exact rational and numerical unit tests for solved.feynman_kac_smc."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.feynman_kac_smc import (
    annealing_bridge_renyi2,
    chatterjee_diaconis_audit,
    empirical_ess_exact,
    optimal_annealing_schedule_exact,
    rao_blackwell_decomposition_exact,
    run_feynman_kac_exact,
    sis_product_collapse_exact,
)


class FeynmanKacSMCTests(unittest.TestCase):
    def test_feynman_kac_telescoping_normalizer_exact(self) -> None:
        mu0 = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
        potentials = [
            [Fraction(2), Fraction(1), Fraction(3)],
            [Fraction(1, 2), Fraction(4), Fraction(1)],
            [Fraction(3), Fraction(2), Fraction(1, 2)],
        ]
        m1 = [
            [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)],
            [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)],
            [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)],
        ]
        m2 = [
            [Fraction(3, 4), Fraction(1, 4), Fraction(0)],
            [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
            [Fraction(1, 2), Fraction(0), Fraction(1, 2)],
        ]
        res = run_feynman_kac_exact(mu0, potentials, [m1, m2, m1])
        self.assertGreater(res.total_mass, Fraction(0))
        self.assertEqual(res.total_mass, res.product_z)
        for eta in res.norm_measures:
            self.assertEqual(sum(eta, Fraction(0)), Fraction(1))

    def test_empirical_ess_sandwich_cv2_and_rigidity_exact(self) -> None:
        # Uniform weights -> ESS = N, CV^2 = 0
        ess_u, cv2_u = empirical_ess_exact([Fraction(3)] * 5)
        self.assertEqual(ess_u, Fraction(5))
        self.assertEqual(cv2_u, Fraction(0))

        # Single survivor -> ESS = 1, CV^2 = N - 1
        ess_d, cv2_d = empirical_ess_exact([0, 0, Fraction(7, 2), 0])
        self.assertEqual(ess_d, Fraction(1))
        self.assertEqual(cv2_d, Fraction(3))

        # General weights: exact ESS = N / (1 + CV^2) and 1 < ESS < N
        w = [Fraction(1, 2), Fraction(2), Fraction(3, 2), Fraction(5)]
        ess, cv2 = empirical_ess_exact(w)
        self.assertEqual(ess, Fraction(4) / (Fraction(1) + cv2))
        self.assertGreater(ess, Fraction(1))
        self.assertLess(ess, Fraction(4))

    def test_sis_exponential_ess_collapse_exact(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 2)]
        q = [Fraction(3, 4), Fraction(1, 4)]
        m2_1, d2_1, ress_1 = sis_product_collapse_exact([p], [q])
        self.assertEqual(m2_1, Fraction(5, 4))
        self.assertAlmostEqual(ress_1, 0.8, places=12)

        for horizon in (4, 8, 16):
            m2_t, d2_t, ress_t = sis_product_collapse_exact([p] * horizon, [q] * horizon)
            self.assertEqual(m2_t, m2_1**horizon)
            self.assertAlmostEqual(d2_t, horizon * d2_1, places=12)
            self.assertAlmostEqual(ress_t, math.exp(-d2_t), places=12)

    def test_chatterjee_diaconis_kl_barrier_exact_oracle(self) -> None:
        p = [0.99, 0.01]
        q = [0.05, 0.95]
        for n_samples in (0, 1, 2, 4, 8):
            audit = chatterjee_diaconis_audit(
                p, q, n_samples=n_samples, t_dev=2.0, compute_exact_l1=True
            )
            self.assertIsNotNone(audit.exact_l1_error)
            assert audit.exact_l1_error is not None
            self.assertGreaterEqual(audit.q_typical_mass, audit.q_chebyshev_floor - 1e-12)
            self.assertLessEqual(audit.l1_error_lower, audit.exact_l1_error + 1e-12)
            if n_samples <= 4:
                self.assertGreater(audit.l1_error_lower, 0.15)

    def test_smc_annealing_bridge_and_optimal_schedule(self) -> None:
        p0 = [0.25, 0.25, 0.25, 0.25]
        energies = [0.0, 1.0, 2.0, 4.0]
        prev_cum = float("inf")
        for t_steps in (1, 2, 4, 8, 16, 32):
            step_d2, cum_d2, bound = annealing_bridge_renyi2(
                p0, energies, beta=4.0, t_steps=t_steps
            )
            self.assertEqual(len(step_d2), t_steps)
            self.assertLessEqual(cum_d2, bound + 1e-12)
            self.assertLess(cum_d2, prev_cum)
            prev_cum = cum_d2

        # Exact Cauchy-Schwarz optimality of inverse-variance spacing
        local_vars = [Fraction(1), Fraction(4), Fraction(9)]
        beta = Fraction(6)
        opt_deltas, min_act = optimal_annealing_schedule_exact(local_vars, beta)
        self.assertEqual(sum(opt_deltas, Fraction(0)), beta)
        act_opt = sum(
            (v * d * d for v, d in zip(local_vars, opt_deltas, strict=True)),
            Fraction(0),
        )
        self.assertEqual(act_opt, min_act)
        # Uniform spacing is strictly suboptimal on non-uniform variances
        unif = [Fraction(2), Fraction(2), Fraction(2)]
        act_unif = sum((v * d * d for v, d in zip(local_vars, unif, strict=True)), Fraction(0))
        self.assertGreater(act_unif, min_act)

    def test_multinomial_resampling_rao_blackwell_and_is_normalizer_exact(self) -> None:
        # Exact exhaustive oracle for M=3 multinomial resamples and IS normalizer
        p = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
        g = [Fraction(2), Fraction(3), Fraction(6)]
        z_true = sum((px * gx for px, gx in zip(p, g, strict=True)), Fraction(0))
        q = [px * gx / z_true for px, gx in zip(p, g, strict=True)]
        chi2 = sum(
            (px * (qx / px - Fraction(1)) ** 2 for px, qx in zip(p, q, strict=True)), Fraction(0)
        )

        m = 3
        mean_zhat = Fraction(0)
        sec_zhat = Fraction(0)
        for xs in itertools.product(range(3), repeat=m):
            prob = Fraction(1)
            z_hat = Fraction(0)
            for idx in xs:
                prob *= p[idx]
                z_hat += g[idx]
            z_hat /= Fraction(m)
            mean_zhat += prob * z_hat
            sec_zhat += prob * z_hat * z_hat
        var_zhat = sec_zhat - mean_zhat * mean_zhat
        self.assertEqual(mean_zhat, z_true)
        self.assertEqual(var_zhat / (z_true * z_true), chi2 / Fraction(m))

        # Exact Law of Total Variance / Rao-Blackwell
        p4 = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)]
        stat = [0, 0, 1, 1]
        f = [Fraction(1), Fraction(5), Fraction(2), Fraction(10)]
        f_hat, var_f, var_hat, within = rao_blackwell_decomposition_exact(p4, stat, f)
        self.assertEqual(f_hat, [Fraction(3), Fraction(3), Fraction(6), Fraction(6)])
        self.assertEqual(var_f, var_hat + within)
        self.assertGreater(within, Fraction(0))
        self.assertLess(var_hat, var_f)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            empirical_ess_exact([])
        with self.assertRaises(ValueError):
            empirical_ess_exact([0, 0])
        with self.assertRaises(ValueError):
            optimal_annealing_schedule_exact([0, 1], 1)
        with self.assertRaises(ValueError):
            annealing_bridge_renyi2([0.5, 0.5], [0.0, 1.0], beta=1.0, t_steps=0)


class IndependentOracleTests(unittest.TestCase):
    """Oracles that do not reuse the closed forms of the module under test."""

    def test_feynman_kac_mass_equals_explicit_path_sum(self) -> None:
        # gamma_T total mass = sum over paths x_0..x_{T-1} of
        #   mu0(x_0) prod_{t<T} G_t(x_t) prod_{t<T-1} M_t(x_t, x_{t+1}).
        rng = random.Random(3)
        for _ in range(8):
            n = rng.randint(1, 3)
            horizon = rng.randint(1, 4)

            def rand_dist() -> list[Fraction]:
                raw = [rng.randint(1, 5) for _ in range(n)]
                return [Fraction(r, sum(raw)) for r in raw]

            mu0 = rand_dist()
            pots = [
                [Fraction(rng.randint(1, 6), rng.randint(1, 3)) for _ in range(n)]
                for _ in range(horizon)
            ]
            kernels = [[rand_dist() for _ in range(n)] for _ in range(horizon)]
            res = run_feynman_kac_exact(mu0, pots, kernels)
            total = Fraction(0)
            for path in itertools.product(range(n), repeat=horizon):
                w = mu0[path[0]]
                for t in range(horizon):
                    w *= pots[t][path[t]]
                    if t + 1 < horizon:
                        w *= kernels[t][path[t]][path[t + 1]]
                total += w
            self.assertEqual(res.total_mass, total)
            self.assertEqual(res.total_mass, res.product_z)

    def test_product_law_chi2_by_direct_enumeration(self) -> None:
        # chi^2 and D_2 of product laws computed on the product space X^T itself.
        steps_p = [
            [Fraction(1, 2), Fraction(1, 2)],
            [Fraction(1, 3), Fraction(2, 3)],
            [Fraction(1, 5), Fraction(1, 5), Fraction(3, 5)],
        ]
        steps_q = [
            [Fraction(3, 4), Fraction(1, 4)],
            [Fraction(0), Fraction(1)],
            [Fraction(1, 2), Fraction(1, 2), Fraction(0)],
        ]
        for horizon in (1, 2, 3):
            ps, qs = steps_p[:horizon], steps_q[:horizon]
            space = itertools.product(*[range(len(p)) for p in ps])
            m2 = Fraction(0)
            for xs in space:
                pv = Fraction(1)
                qv = Fraction(1)
                for t, x in enumerate(xs):
                    pv *= ps[t][x]
                    qv *= qs[t][x]
                m2 += qv * qv / pv
            got, d2, ress = sis_product_collapse_exact(ps, qs)
            self.assertEqual(got, m2)  # 1 + chi^2 on the product space
            self.assertAlmostEqual(d2, math.log(float(m2)), places=12)
            self.assertAlmostEqual(ress, 1.0 / float(m2), places=12)

    def test_identical_laws_have_no_collapse_and_validation(self) -> None:
        p = [Fraction(1, 3)] * 3
        m2, d2, ress = sis_product_collapse_exact([p] * 5, [p] * 5)
        self.assertEqual((m2, d2, ress), (Fraction(1), 0.0, 1.0))
        with self.assertRaises(ValueError):
            sis_product_collapse_exact([p], [p, p])
        with self.assertRaises(ValueError):
            sis_product_collapse_exact([[Fraction(0), Fraction(1)]], [[Fraction(1, 2)] * 2])

    def test_is_l1_lower_bound_against_exhaustive_enumeration(self) -> None:
        p = [0.6, 0.3, 0.1]
        q = [0.1, 0.3, 0.6]
        t_dev = 0.8
        kl = sum(qi * math.log(qi / pi) for pi, qi in zip(p, q))
        var_q = sum(qi * (math.log(qi / pi) - kl) ** 2 for pi, qi in zip(p, q))
        thr = math.exp(kl - t_dev)
        in_a = [qi / pi >= thr for pi, qi in zip(p, q)]
        q_a = sum(qi for qi, a in zip(q, in_a) if a)
        self.assertGreaterEqual(q_a, 1 - var_q / t_dev**2 - 1e-12)  # Chebyshev under q
        for n in (1, 2, 3, 5):
            err = 0.0
            miss = 0.0
            for xs in itertools.product(range(3), repeat=n):
                prob = math.prod(p[x] for x in xs)
                zhat = sum(q[x] / p[x] for x in xs if in_a[x]) / n
                err += prob * abs(zhat - q_a)
                if not any(in_a[x] for x in xs):
                    miss += prob
            self.assertGreaterEqual(miss, 1 - n * math.exp(t_dev - kl) - 1e-12)
            bound = max(0.0, 1 - var_q / t_dev**2) * max(0.0, 1 - n * math.exp(t_dev - kl))
            self.assertGreaterEqual(err + 1e-12, bound)  # float sanity, non-certificate

    def test_is_normalizer_variance_by_enumeration_other_space(self) -> None:
        p = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
        g = [Fraction(1), Fraction(5), Fraction(1, 2)]
        z = sum(a * b for a, b in zip(p, g))
        chi2 = sum(a * (a * b / z / a - 1) ** 2 for a, b in zip(p, g))
        for n in (1, 2, 4):
            mean = Fraction(0)
            second = Fraction(0)
            for xs in itertools.product(range(3), repeat=n):
                prob = math.prod(p[x] for x in xs)
                zh = sum(g[x] for x in xs) / n
                mean += prob * zh
                second += prob * zh * zh
            self.assertEqual(mean, z)
            self.assertEqual((second - mean * mean) / (z * z), chi2 / n)

    def test_schedule_optimum_is_unique_minimiser_exactly(self) -> None:
        rng = random.Random(21)
        for _ in range(40):
            t = rng.randint(1, 5)
            v = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(t)]
            beta = Fraction(rng.randint(0, 12), rng.randint(1, 3))
            opt, min_act = optimal_annealing_schedule_exact(v, beta)
            self.assertEqual(sum(opt), beta)
            cost = lambda ds: sum((vi * d * d for vi, d in zip(v, ds)), Fraction(0))  # noqa: E731
            self.assertEqual(cost(opt), min_act)
            if t >= 2:
                shift = Fraction(rng.randint(1, 5), 7)
                alt = list(opt)
                alt[0] += shift
                alt[1] -= shift
                self.assertGreater(cost(alt), min_act)  # strictly worse off the optimum
            # Cauchy-Schwarz lower bound for random feasible schedules
            raw = [Fraction(rng.randint(0, 9)) for _ in range(t)]
            if sum(raw) > 0:
                feas = [beta * r / sum(raw) for r in raw]
                self.assertGreaterEqual(cost(feas), min_act)

    def test_tempering_bound_with_exact_variance_sup_and_edges(self) -> None:
        p0 = [0.5, 0.5]
        energies = [0.0, 1.0]
        # Bernoulli family: Var_{P_gamma}(U) <= 1/4 (Popoviciu), so D_2 <= Delta^2 / 4.
        for beta in (0.0, 0.5, 3.0, 10.0):
            for t_steps in (1, 3, 7):
                steps, cum, bound = annealing_bridge_renyi2(
                    p0, energies, beta=beta, t_steps=t_steps
                )
                self.assertGreaterEqual(min(steps), -1e-15)
                self.assertLessEqual(cum, bound + 1e-12)
                for d2 in steps:
                    self.assertLessEqual(d2, 0.25 * (beta / t_steps) ** 2 + 1e-12)
        steps0, cum0, _ = annealing_bridge_renyi2(p0, energies, beta=0.0, t_steps=4)
        self.assertEqual(cum0, 0.0)
        with self.assertRaises(ValueError):
            annealing_bridge_renyi2(p0, energies, beta=-1.0, t_steps=2)
        with self.assertRaises(ValueError):
            annealing_bridge_renyi2([0.5, 0.0], energies, beta=1.0, t_steps=2)

    def test_gaussian_tempering_remark_symbolic_not_formalized(self) -> None:
        # Informal remark (NOT in Lean): tilting N(0, s2) by exp(-g x) gives N(-g s2, s2), and
        # D_2(N(m1, s2) || N(m0, s2)) = (m1 - m0)^2 / s2, i.e. exactly V * Delta^2 with V = s2.
        import sympy as sp

        x = sp.symbols("x", real=True)
        s2 = sp.Rational(3, 2)
        g, delta = sp.Rational(1, 2), sp.Rational(2, 3)

        def dens(mean):
            return sp.exp(-((x - mean) ** 2) / (2 * s2)) / sp.sqrt(2 * sp.pi * s2)

        m0, m1 = -g * s2, -(g + delta) * s2
        # Complete the square: dens(m1)^2/dens(m0) = C * dens(2*m1 - m0); then the integral is C.
        integrand = dens(m1) ** 2 / dens(m0)
        mu = 2 * m1 - m0
        const = sp.simplify(integrand.subs(x, mu) / dens(mu).subs(x, mu))
        self.assertEqual(sp.simplify(integrand - const * dens(mu)), 0)
        self.assertEqual(sp.simplify(const - sp.exp(s2 * delta**2)), 0)


if __name__ == "__main__":
    unittest.main()
