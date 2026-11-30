"""Exact unit tests for screening cascades, multi-fidelity CV, and VoI stopping (Entry 29)."""

from __future__ import annotations

import itertools
import math
import unittest
from fractions import Fraction

from solved.multifidelity_funnel import (
    ScreeningStage,
    bayesian_voi_eval,
    cascade_expected_cost_exact,
    multifidelity_cost_threshold_exact,
    multifidelity_cv_eval,
    right_censoring_exact,
    smith_optimal_order,
)


class MultiFidelityFunnelTests(unittest.TestCase):
    def test_smith_cascade_global_optimality_all_permutations(self) -> None:
        stages = [
            ScreeningStage("fast_filter", Fraction(2), Fraction(1, 2)),  # ratio = 4
            ScreeningStage("mid_filter", Fraction(10), Fraction(1, 5)),  # ratio = 25/2 = 12.5
            ScreeningStage("slow_filter", Fraction(60), Fraction(1, 10)),  # ratio = 200/3
            ScreeningStage("cheap_weak", Fraction(1), Fraction(4, 5)),  # ratio = 5
        ]
        opt = smith_optimal_order(stages)
        opt_cost = cascade_expected_cost_exact(opt)
        for perm in itertools.permutations(stages):
            cost = cascade_expected_cost_exact(list(perm))
            self.assertGreaterEqual(cost, opt_cost)
        # Strictly cheaper than reverse order
        self.assertLess(opt_cost, cascade_expected_cost_exact(list(reversed(opt))))

    def test_multifidelity_cv_phase_transition(self) -> None:
        # rho = 0.8 => s = 0.6 => threshold = (1 - 0.6)/(1 + 0.6) = 1/4 = 0.25
        sigma_x_sq, c_x, budget, rho = 4.0, 100.0, 10000.0, 0.8
        # Below threshold: c_y = 10 => c_y/c_x = 0.1 < 0.25 => MFMC beats HF
        good = multifidelity_cv_eval(sigma_x_sq, c_x, 10.0, budget, rho)
        self.assertAlmostEqual(good.cost_ratio_threshold, 0.25, places=14)
        self.assertTrue(good.mf_beats_hf)
        self.assertLess(good.mf_min_variance, good.hf_variance)
        self.assertAlmostEqual(good.n1_opt * c_x + good.n2_opt * 10.0, budget, places=10)
        # Verify optimality against nearby perturbations
        for scale in [0.7, 0.9, 1.1, 1.4]:
            n1_alt = good.n1_opt * scale
            n2_alt = (budget - n1_alt * c_x) / 10.0
            if n2_alt > 0:
                alt_var = sigma_x_sq * ((1.0 - rho**2) / n1_alt + (rho**2) / n2_alt)
                self.assertGreater(alt_var, good.mf_min_variance)

        # Exact rational threshold at s = 3/5 (rho = 4/5): (1 - 3/5)/(1 + 3/5) = 1/4
        self.assertEqual(multifidelity_cost_threshold_exact(Fraction(3, 5)), Fraction(1, 4))
        # At threshold: c_y = 25 => exact tie in variance
        tie = multifidelity_cv_eval(sigma_x_sq, c_x, 25.0, budget, rho)
        self.assertAlmostEqual(tie.mf_min_variance, tie.hf_variance, places=13)

        # Above threshold: c_y = 40 => pure HF strictly better than MFMC
        bad = multifidelity_cv_eval(sigma_x_sq, c_x, 40.0, budget, rho)
        self.assertFalse(bad.mf_beats_hf)
        self.assertGreater(bad.mf_min_variance, bad.hf_variance)

    def test_right_censoring_bias_and_strict_variance_contraction(self) -> None:
        w = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
        y = [Fraction(1), Fraction(4), Fraction(10)]
        res = right_censoring_exact(w, y, Fraction(5))
        # Bias = (1/4) * (10 - 5) = 5/4
        self.assertEqual(res.bias, Fraction(5, 4))
        self.assertLess(res.var_censored, res.var_true)

        # Cutoff above max(y): zero bias, identical variance
        uncens = right_censoring_exact(w, y, Fraction(20))
        self.assertEqual(uncens.bias, Fraction(0))
        self.assertEqual(uncens.var_censored, uncens.var_true)

    def test_bayesian_voi_stopping_and_sharp_2pt_attainment(self) -> None:
        sigma_sq, tau_sq, delta = 9.0, 3.0, 2.0
        rep = bayesian_voi_eval(sigma_sq, tau_sq, delta)
        self.assertAlmostEqual(rep.sigma_post_sq, 2.25, places=14)
        self.assertAlmostEqual(rep.sigma_tilde_sq, 6.75, places=14)
        self.assertAlmostEqual(
            rep.voi_ceiling,
            rep.sigma_tilde_sq / (2.0 * (math.sqrt(delta**2 + rep.sigma_tilde_sq) + delta)),
            places=14,
        )
        self.assertLessEqual(rep.voi_ceiling, rep.universal_ceiling)

        # Check distribution-free bound on asymmetric discrete distributions with mean 0 and var = sigma_tilde_sq
        s_std = math.sqrt(rep.sigma_tilde_sq)
        for p in [0.1, 0.25, 0.5, 0.8]:
            z_hi = s_std * math.sqrt((1.0 - p) / p)
            z_lo = -s_std * math.sqrt(p / (1.0 - p))
            voi = p * max(z_hi - delta, 0.0) + (1.0 - p) * max(z_lo - delta, 0.0)
            self.assertLessEqual(voi, rep.voi_ceiling + 1e-13)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            cascade_expected_cost_exact([ScreeningStage("bad", Fraction(1), Fraction(1))])
        with self.assertRaises(ValueError):
            multifidelity_cv_eval(1.0, 10.0, 1.0, 100.0, 1.0)
        with self.assertRaises(ValueError):
            right_censoring_exact([Fraction(1, 2)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            bayesian_voi_eval(1.0, 1.0, -0.1)


if __name__ == "__main__":
    unittest.main()
