"""Exact unit tests for assay reliability attenuation and anytime-valid e-values (Entry 22)."""

from __future__ import annotations

import itertools
import unittest
from fractions import Fraction

from solved.anytime_evalue import ville_and_stopping_audit
from solved.reliability import (
    assay_attenuation_exact,
    evalue_mixture_growth,
    min_replicates_for_icc,
    peeking_type1_independent_stages,
    spearman_brown_exact,
    ville_stopped_check_exact,
)


class ReliabilityTests(unittest.TestCase):
    def test_spearman_brown_inversion_and_diminishing_returns(self) -> None:
        # Single-replicate ICC rho = 1/2, target rho* = 4/5 -> exact k >= (4/5 * 1/2)/(1/2 * 1/5) = 4
        rho = Fraction(1, 2)
        target = Fraction(4, 5)
        k_req = min_replicates_for_icc(rho, target)
        self.assertEqual(k_req, 4)
        self.assertEqual(spearman_brown_exact(rho, 4), Fraction(4, 5))
        self.assertLess(spearman_brown_exact(rho, 3), target)

        # Strict diminishing marginal gains
        d1 = spearman_brown_exact(rho, 2) - spearman_brown_exact(rho, 1)
        d2 = spearman_brown_exact(rho, 3) - spearman_brown_exact(rho, 2)
        d3 = spearman_brown_exact(rho, 4) - spearman_brown_exact(rho, 3)
        self.assertGreater(d1, d2)
        self.assertGreater(d2, d3)
        self.assertGreater(d3, 0)

    def test_assay_noise_r2_attenuation_and_mse_floor(self) -> None:
        # 4-point uniform product space: Y_true in {-2, 2} independent of eps in {-1, 1}
        # Var(Y_true) = 4, Var(eps) = 1 -> reliability rho_Y = 4/5
        probs = [Fraction(1, 4)] * 4
        y_true = [Fraction(-2), Fraction(-2), Fraction(2), Fraction(2)]
        eps = [Fraction(-1), Fraction(1), Fraction(-1), Fraction(1)]
        # Imperfect predictor correlated with Y_true but independent of eps
        y_hat = [Fraction(-1), Fraction(-1), Fraction(3), Fraction(3)]
        rep = assay_attenuation_exact(probs, y_true, eps, y_hat)
        self.assertEqual(rep.reliability, Fraction(4, 5))
        self.assertEqual(rep.var_obs, rep.var_true + rep.var_eps)
        self.assertEqual(rep.r2_obs, rep.reliability * rep.r2_true)
        self.assertLessEqual(rep.r2_obs, rep.reliability)
        self.assertEqual(rep.mse_obs, rep.mse_true + rep.var_eps)
        self.assertGreaterEqual(rep.mse_obs, rep.var_eps)

        # Oracle predictor Y_hat = Y_true attains the exact ceiling rho_Y and MSE floor Var(eps)
        rep_oracle = assay_attenuation_exact(probs, y_true, eps, y_true)
        self.assertEqual(rep_oracle.r2_obs, rep_oracle.reliability)
        self.assertEqual(rep_oracle.mse_obs, rep_oracle.var_eps)

    def test_ville_maximal_inequality_and_peeking_contrast(self) -> None:
        # 2-step fair-coin betting martingale on 4 outcomes (HH, HT, TH, TT):
        # M_0 = 1; bet all on H at step 1 (M_1 = 2 on H*, 0 on T*);
        # bet half on H at step 2 (M_2 = 3 on HH, 1 on HT, 0 on T*).
        probs = [Fraction(1, 4)] * 4
        process = [
            [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
            [Fraction(2), Fraction(2), Fraction(0), Fraction(0)],
            [Fraction(3), Fraction(1), Fraction(0), Fraction(0)],
        ]
        for c in [Fraction(3, 2), Fraction(2), Fraction(3)]:
            hit_p, e_tau, ville_ub = ville_stopped_check_exact(probs, process, c)
            self.assertLessEqual(e_tau, Fraction(1))
            self.assertLessEqual(hit_p, ville_ub)

        # Contrast: naive 2-step p-value peeking at alpha = 1/20 inflates error to 39/400 > 1/20
        alpha = Fraction(1, 20)
        peeking_err = 2 * alpha - alpha**2
        self.assertEqual(peeking_err, Fraction(39, 400))
        self.assertGreater(peeking_err, alpha)

    def test_optional_stopping_for_all_stopping_times_on_small_trees(self) -> None:
        # Exhaustive oracle: enumerate EVERY stopping time of the natural filtration (any
        # choice of stop/continue per history atom), not only first-passage times.
        probs = [Fraction(1, 8)] * 8
        for up, terminal in ((Fraction(2), Fraction(1)), (Fraction(3, 2), Fraction(27, 64))):
            paths = []
            for bits in itertools.product((0, 1), repeat=3):
                m = [Fraction(1)]
                for b in bits:
                    m.append(m[-1] * (up if b else 0))
                paths.append(m)
            _, _, best_e, _ = ville_and_stopping_audit(probs, paths, Fraction(1, 2))
            # E[M_tau] <= E[M_0] = 1 for every stopping time, with equality at tau = 0
            self.assertEqual(best_e, 1)
            expected_terminal = sum((p * path[-1] for p, path in zip(probs, paths, strict=True)))
            self.assertEqual(expected_terminal, terminal)  # martingale: 1; supermartingale: <1
        # a supermartingale with a non-monotone path (3 then ... ) and a lower threshold
        probs4 = [Fraction(1, 4)] * 4
        paths4 = [
            [Fraction(1), Fraction(2), Fraction(3)],
            [Fraction(1), Fraction(2), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(0)],
        ]
        _, _, best_e, _ = ville_and_stopping_audit(probs4, paths4, Fraction(1, 3))
        self.assertEqual(best_e, 1)

    def test_first_passage_time_matches_exhaustive_bound(self) -> None:
        probs = [Fraction(1, 8)] * 8
        paths = []
        for bits in itertools.product((0, 1), repeat=3):
            m = [Fraction(1)]
            for b in bits:
                m.append(m[-1] * (Fraction(3, 2) if b else Fraction(1, 2)))
            paths.append(m)
        process = [[paths[w][t] for w in range(8)] for t in range(4)]
        for c in (Fraction(1, 2), Fraction(3, 2), Fraction(9, 4), Fraction(4)):
            hit_p, e_tau, ville_ub = ville_stopped_check_exact(probs, process, c)
            self.assertLessEqual(e_tau, 1)
            self.assertLessEqual(hit_p, ville_ub)

    def test_peeking_inflation_by_enumeration(self) -> None:
        # independent stages: enumerate all 2^k rejection patterns
        for alpha in (Fraction(1, 20), Fraction(1, 10), Fraction(1, 3), Fraction(9, 10)):
            for stages in range(1, 7):
                total = Fraction(0)
                for pattern in itertools.product((False, True), repeat=stages):
                    if any(pattern):
                        prob = Fraction(1)
                        for rejected in pattern:
                            prob *= alpha if rejected else 1 - alpha
                        total += prob
                self.assertEqual(total, peeking_type1_independent_stages(alpha, stages))
                self.assertLessEqual(total, stages * alpha)  # Bonferroni
                if stages >= 2:
                    self.assertGreater(total, alpha)
                else:
                    self.assertEqual(total, alpha)
        with self.assertRaises(ValueError):
            peeking_type1_independent_stages(Fraction(0), 2)
        with self.assertRaises(ValueError):
            peeking_type1_independent_stages(Fraction(1, 2), 0)

    def test_evalue_gro_optimality_and_logarithmic_mixture_regret(self) -> None:
        p = [0.5, 0.3, 0.2]
        q = [0.2, 0.5, 0.3]
        # Candidate e-values: exact GRO likelihood ratio Q/P and a suboptimal tilted e-value
        e_gro = [qx / px for qx, px in zip(q, p, strict=True)]
        e_sub = [0.8, 1.2, 1.2]  # E_P = 0.4 + 0.36 + 0.24 = 1.0
        kl, g_mix, member_lb = evalue_mixture_growth(p, q, [0.5, 0.5], [e_gro, e_sub])
        self.assertLessEqual(g_mix, kl + 1e-12)
        for lb in member_lb:
            self.assertLessEqual(lb, g_mix + 1e-12)
        # Single GRO e-value achieves KL(Q || P) identically
        kl_s, g_gro, _ = evalue_mixture_growth(p, q, [1.0], [e_gro])
        self.assertAlmostEqual(g_gro, kl_s, places=14)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            spearman_brown_exact(Fraction(1), 2)
        with self.assertRaises(ValueError):
            min_replicates_for_icc(Fraction(0), Fraction(1, 2))
        with self.assertRaises(ValueError):
            ville_stopped_check_exact([Fraction(1)], [[Fraction(1)]], Fraction(0))
        with self.assertRaises(ValueError):
            evalue_mixture_growth([0.0, 1.0], [0.5, 0.5], [1.0], [[1.0, 1.0]])


if __name__ == "__main__":
    unittest.main()
