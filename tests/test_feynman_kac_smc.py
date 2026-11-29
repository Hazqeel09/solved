"""Exact rational and numerical unit tests for solved.feynman_kac_smc."""

from __future__ import annotations

import itertools
import math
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


if __name__ == "__main__":
    unittest.main()
