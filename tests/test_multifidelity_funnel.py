"""Exact unit tests for screening cascades, multi-fidelity CV, and VoI stopping (Entry 29)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.multifidelity_funnel import (
    ScreeningStage,
    bayesian_voi_eval,
    cascade_expected_cost_exact,
    gaussian_preposterior_variance_exact,
    mfmc_estimator_variance_exact,
    multifidelity_constrained_eval,
    multifidelity_cost_threshold_exact,
    multifidelity_cv_eval,
    right_censoring_exact,
    scarf_bound_holds,
    scarf_extremal_law,
    smith_optimal_order,
)


class MultiFidelityFunnelTests(unittest.TestCase):
    # Float and tolerance checks in this class are non-certificate sanity checks; the exact
    # (Fraction) oracle tests are in IndependentOracleTests below.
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

    def test_bayesian_voi_ceiling_float_sanity_on_two_point_laws(self) -> None:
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


class IndependentOracleTests(unittest.TestCase):
    def test_estimator_variance_matches_model_formula(self) -> None:
        # Variance of the actual estimator (coefficient expansion) equals the model
        # var_x ((1 - rho^2)/n1 + rho^2/n2) used in the Lean statement.
        var_x, var_y, cov = Fraction(9), Fraction(4), Fraction(3)
        rho_sq = cov**2 / (var_x * var_y)
        for n1, n2 in [(1, 1), (1, 5), (3, 3), (4, 10), (7, 8)]:
            exact = mfmc_estimator_variance_exact(var_x, var_y, cov, n1, n2)
            model = var_x * ((1 - rho_sq) / n1 + rho_sq / n2)
            self.assertEqual(exact, model)
        # n2 = n1 recovers the plain Monte Carlo variance var_x / n1
        self.assertEqual(mfmc_estimator_variance_exact(var_x, var_y, cov, 6, 6), var_x / 6)
        with self.assertRaises(ValueError):
            mfmc_estimator_variance_exact(var_x, var_y, cov, 5, 4)
        with self.assertRaises(ValueError):
            mfmc_estimator_variance_exact(var_x, var_y, Fraction(7), 1, 2)

    def test_constrained_threshold_by_line_search(self) -> None:
        # rho = 4/5 (s = 3/5, threshold 1/4). Dense rational line search over n1 <= n2 on the
        # budget line n1 c_x + n2 c_y = B: the constrained minimum beats HF iff c_y/c_x < 1/4.
        rho_sq = Fraction(16, 25)
        sigma, c_x, budget = Fraction(4), Fraction(100), Fraction(10000)
        hf = sigma * c_x / budget
        for c_y, expect in [
            (Fraction(10), True),
            (Fraction(24), True),
            (Fraction(25), False),  # exact tie at the threshold
            (Fraction(40), False),
            (Fraction(100), False),
            (Fraction(1), True),
        ]:
            best = None
            steps = 4000
            n1_max = budget / (c_x + c_y)  # n1 <= n2 <=> n1 <= B/(c_x + c_y)
            for k in range(1, steps + 1):
                n1 = n1_max * k / steps
                n2 = (budget - n1 * c_x) / c_y
                self.assertGreaterEqual(n2, n1)
                var = sigma * ((1 - rho_sq) / n1 + rho_sq / n2)
                best = var if best is None else min(best, var)
            assert best is not None
            if expect:
                self.assertLess(best, hf, msg=f"c_y={c_y}")
            else:
                self.assertGreaterEqual(best, hf, msg=f"c_y={c_y}")
            rep = multifidelity_constrained_eval(4.0, 100.0, float(c_y), 10000.0, 0.8)
            self.assertEqual(rep.beats_hf, expect)
            self.assertAlmostEqual(rep.variance, float(best), delta=abs(float(best)) * 1e-2 + 1e-9)

    def test_constraint_active_when_low_fidelity_is_expensive(self) -> None:
        # c_y / c_x = 5: the unconstrained optimum has n2 < n1 and is infeasible; the constrained
        # optimum sits at n1 = n2 and is worse than pure HF.
        rep = multifidelity_constrained_eval(4.0, 100.0, 500.0, 10000.0, 0.8)
        self.assertFalse(rep.unconstrained_feasible)
        self.assertAlmostEqual(rep.n1, rep.n2, places=12)
        self.assertGreater(rep.variance, rep.hf_variance)
        unc = multifidelity_cv_eval(4.0, 100.0, 500.0, 10000.0, 0.8)
        self.assertLess(unc.n2_opt, unc.n1_opt)
        with self.assertRaises(ValueError):
            multifidelity_constrained_eval(4.0, 100.0, 5.0, 10000.0, 0.0)

    def test_threshold_region_implies_feasible_unconstrained_optimum(self) -> None:
        rng = random.Random(5)
        for _ in range(200):
            rho = rng.uniform(0.05, 0.99)
            c_x = rng.uniform(1.0, 100.0)
            c_y = c_x * rng.uniform(0.001, 1.5)
            rep = multifidelity_cv_eval(1.0, c_x, c_y, 1000.0, rho)
            if rep.mf_beats_hf and rep.hf_variance - rep.mf_min_variance > 1e-9:
                self.assertGreaterEqual(rep.n2_opt, rep.n1_opt)

    def test_smith_rule_random_instances_against_all_permutations(self) -> None:
        rng = random.Random(21)
        for _ in range(30):
            k = rng.randint(2, 6)
            stages = [
                ScreeningStage(
                    f"s{i}", Fraction(rng.randint(1, 20)), Fraction(rng.randint(1, 9), 10)
                )
                for i in range(k)
            ]
            best = min(cascade_expected_cost_exact(list(p)) for p in itertools.permutations(stages))
            self.assertEqual(cascade_expected_cost_exact(smith_optimal_order(stages)), best)

    def test_scarf_bound_random_finite_laws_and_attainment(self) -> None:
        rng = random.Random(9)
        for _ in range(300):
            k = rng.randint(2, 5)
            raw = [rng.randint(1, 9) for _ in range(k)]
            total = sum(raw)
            weights = [Fraction(r, total) for r in raw]
            values = [Fraction(rng.randint(-8, 8), rng.randint(1, 3)) for _ in range(k)]
            delta = Fraction(rng.randint(-6, 6), rng.randint(1, 3))
            self.assertTrue(scarf_bound_holds(weights, values, delta))
        # attainment: delta = 3, v = 16 gives r = 5, atoms 8 and -2, weights 1/5 and 4/5
        w, z = scarf_extremal_law(Fraction(16), Fraction(3))
        self.assertEqual(w, [Fraction(1, 5), Fraction(4, 5)])
        self.assertEqual(z, [Fraction(8), Fraction(-2)])
        self.assertEqual(sum(a * b for a, b in zip(w, z, strict=True)), 0)
        self.assertEqual(sum(a * b * b for a, b in zip(w, z, strict=True)), 16)
        tail = sum(a * max(b - 3, 0) for a, b in zip(w, z, strict=True))
        self.assertEqual(tail, (5 - 3) / Fraction(2))
        # slack: a symmetric two-point law strictly below the bound
        self.assertLess(
            sum(
                a * max(b - 3, 0)
                for a, b in zip([Fraction(1, 2)] * 2, [Fraction(4), Fraction(-4)], strict=True)
            ),
            Fraction(1),
        )
        with self.assertRaises(ValueError):
            scarf_extremal_law(Fraction(2), Fraction(1))  # 1 + 2 = 3 is not a square
        with self.assertRaises(ValueError):
            scarf_extremal_law(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            scarf_bound_holds([Fraction(1, 2)], [Fraction(1)], Fraction(0))

    def test_gaussian_preposterior_variance_by_regression(self) -> None:
        for sigma_sq, tau_sq in [
            (Fraction(9), Fraction(3)),
            (Fraction(1), Fraction(1)),
            (Fraction(2), Fraction(7, 3)),
        ]:
            reduction = gaussian_preposterior_variance_exact(sigma_sq, tau_sq)
            self.assertEqual(reduction, sigma_sq**2 / (sigma_sq + tau_sq))
            # posterior variance by precision addition
            post = 1 / (1 / sigma_sq + 1 / tau_sq)
            self.assertEqual(sigma_sq - post, reduction)
        with self.assertRaises(ValueError):
            gaussian_preposterior_variance_exact(Fraction(0), Fraction(1))

    def test_censoring_matches_direct_enumeration(self) -> None:
        rng = random.Random(2)
        for _ in range(50):
            k = rng.randint(2, 5)
            raw = [rng.randint(1, 5) for _ in range(k)]
            w = [Fraction(r, sum(raw)) for r in raw]
            y = [Fraction(rng.randint(-5, 15)) for _ in range(k)]
            c = Fraction(rng.randint(-3, 12))
            res = right_censoring_exact(w, y, c)
            self.assertEqual(
                res.bias, sum(wi * max(yi - c, 0) for wi, yi in zip(w, y, strict=True))
            )
            self.assertLessEqual(res.var_censored, res.var_true)


if __name__ == "__main__":
    unittest.main()
