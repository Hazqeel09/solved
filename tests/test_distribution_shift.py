"""Exact rational and numerical unit tests for solved.distribution_shift."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.distribution_shift import (
    active_anchoring_chi2_exact,
    clipped_iw_exact,
    concept_drift_floor_exact,
    fin_chi2_exact,
    fin_kl_float,
    fin_mean_exact,
    fin_tv_exact,
    fin_var_exact,
    mix_dist_exact,
    multi_target_conflict_exact,
    optimal_clipped_iw_threshold,
    optimal_discrete_coupling_exact,
    tv_attainment_loss_exact,
)


class DistributionShiftTests(unittest.TestCase):
    def test_tv_risk_shift_and_optimal_coupling_exact(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        q = [Fraction(1, 5), Fraction(3, 5), Fraction(1, 5)]
        tv = fin_tv_exact(p, q)
        a, b = Fraction(-2), Fraction(5)

        l_star = tv_attainment_loss_exact(p, q, a, b)
        self.assertEqual(fin_mean_exact(q, l_star) - fin_mean_exact(p, l_star), (b - a) * tv)

        # Arbitrary bounded loss stays within (b - a) * TV
        loss = [Fraction(0), Fraction(3), Fraction(1)]
        self.assertLessEqual(abs(fin_mean_exact(q, loss) - fin_mean_exact(p, loss)), (b - a) * tv)

        # Optimal 0-1 coupling matches marginals and attains TV identically
        pi = optimal_discrete_coupling_exact(p, q)
        for i in range(3):
            self.assertEqual(sum(pi[i], Fraction(0)), p[i])
            self.assertEqual(sum((pi[r][i] for r in range(3)), Fraction(0)), q[i])
            for j in range(3):
                self.assertGreaterEqual(pi[i][j], Fraction(0))
        cost_01 = sum(
            (pi[i][j] for i in range(3) for j in range(3) if i != j),
            Fraction(0),
        )
        self.assertEqual(cost_01, tv)

        # Zero-TV edge case
        pi_id = optimal_discrete_coupling_exact(p, p)
        self.assertEqual(
            sum((pi_id[i][j] for i in range(3) for j in range(3) if i != j), Fraction(0)),
            Fraction(0),
        )

    def test_iw_variance_decomposition_and_sign_reversal_case(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 2)]
        q = [Fraction(1, 4), Fraction(3, 4)]
        w = [qx / px for px, qx in zip(p, q, strict=True)]
        chi2 = fin_chi2_exact(q, p)
        self.assertEqual(fin_var_exact(p, w), chi2)

        # Verify exact decomposition Var_p(w*l) = E_q[(w-1)*l^2] + Var_q(l)
        # including the anti-correlated variance-reduction case l = (10, 1)
        for loss in (
            [Fraction(3), Fraction(3)],
            [Fraction(10), Fraction(1)],
            [Fraction(1), Fraction(4)],
        ):
            wl = [wx * lx for wx, lx in zip(w, loss, strict=True)]
            self.assertEqual(fin_mean_exact(p, wl), fin_mean_exact(q, loss))
            self.assertEqual(
                fin_mean_exact(p, [v * v for v in wl]),
                fin_mean_exact(q, [wx * lx * lx for wx, lx in zip(w, loss, strict=True)]),
            )
            self.assertEqual(
                fin_var_exact(p, wl),
                fin_mean_exact(q, [(wx - 1) * lx * lx for wx, lx in zip(w, loss, strict=True)])
                + fin_var_exact(q, loss),
            )
            c = min(loss)
            self.assertGreaterEqual(
                fin_mean_exact(p, [v * v for v in wl]),
                c * c * (Fraction(1) + chi2),
            )

    def test_concept_drift_floor_and_ben_david_bound(self) -> None:
        p = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)]
        q = [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)]
        f_p = [Fraction(1, 10), Fraction(9, 10), Fraction(1, 2)]
        f_q = [Fraction(8, 10), Fraction(2, 10), Fraction(1, 2)]
        floor, h_opt = concept_drift_floor_exact(p, q, f_p, f_q)

        def abs_risk(dist: list[Fraction], h: list[Fraction], f: list[Fraction]) -> Fraction:
            return fin_mean_exact(dist, [abs(hx - fx) for hx, fx in zip(h, f, strict=True)])

        self.assertEqual(abs_risk(p, h_opt, f_p) + abs_risk(q, h_opt, f_q), floor)
        # Any other hypothesis must have joint risk >= floor and obey sharp Ben-David
        h_test = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
        self.assertGreaterEqual(abs_risk(p, h_test, f_p) + abs_risk(q, h_test, f_q), floor)
        self.assertLessEqual(
            abs_risk(q, h_test, f_q),
            abs_risk(p, h_test, f_p)
            + fin_tv_exact(p, q)
            + abs_risk(p, h_opt, f_p)
            + abs_risk(q, h_opt, f_q),
        )

    def test_multi_target_pythagorean_and_pairwise_conflict_exact(self) -> None:
        weights = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)]
        p0 = [Fraction(1, 2), Fraction(1, 2)]
        targets = [
            [Fraction(8), Fraction(5)],
            [Fraction(7), Fraction(6)],
            [Fraction(6), Fraction(8)],
            [Fraction(5), Fraction(9)],
        ]
        res = multi_target_conflict_exact(weights, [p0] * 4, targets)
        self.assertEqual(res.consensus_target, (Fraction(13, 2), Fraction(7)))
        self.assertEqual(res.irreducible_conflict, Fraction(15, 8))

        # Check exact Pythagorean decomposition for an arbitrary predictor h
        h = [Fraction(10), Fraction(4)]
        mix_mse = sum(
            (
                weights[s] * fin_mean_exact(p0, [(h[x] - targets[s][x]) ** 2 for x in range(2)])
                for s in range(4)
            ),
            Fraction(0),
        )
        excess = fin_mean_exact(
            res.pooled_marginal,
            [(h[x] - res.consensus_target[x]) ** 2 for x in range(2)],
        )
        self.assertEqual(mix_mse, excess + res.irreducible_conflict)

        # Check closed-form shared-marginal pairwise identity
        pairwise = Fraction(1, 2) * sum(
            (
                weights[s]
                * weights[t]
                * fin_mean_exact(p0, [(targets[s][x] - targets[t][x]) ** 2 for x in range(2)])
                for s in range(4)
                for t in range(4)
            ),
            Fraction(0),
        )
        self.assertEqual(pairwise, res.irreducible_conflict)

    def test_active_anchoring_chi2_collapse_and_contraction(self) -> None:
        # Completely disjoint supports: exact equality with (1 - lambda) / lambda
        p_disj = [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)]
        q_disj = [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)]
        for lam in (Fraction(1, 20), Fraction(1, 5), Fraction(1, 2), Fraction(1)):
            chi2_val, cap = active_anchoring_chi2_exact(p_disj, q_disj, lam)
            self.assertEqual(chi2_val, cap)

        # Overlapping shift: strict cap + linear contraction in lambda
        p_s = [Fraction(9, 20), Fraction(9, 20), Fraction(1, 20), Fraction(1, 20)]
        q_s = [Fraction(1, 20), Fraction(1, 20), Fraction(9, 20), Fraction(9, 20)]
        base_chi2 = fin_chi2_exact(q_s, p_s)
        c1, cap1 = active_anchoring_chi2_exact(p_s, q_s, Fraction(1, 10))
        c2, cap2 = active_anchoring_chi2_exact(p_s, q_s, Fraction(1, 4))
        self.assertLess(c1, cap1)
        self.assertLess(c2, cap2)
        self.assertLessEqual(c1, Fraction(9, 10) * base_chi2)
        self.assertLessEqual(c2, (Fraction(3, 4) / Fraction(9, 10)) * c1)
        self.assertEqual(mix_dist_exact(p_s, q_s, Fraction(1)), q_s)

    def test_clipped_iw_and_shift_envelope_hierarchy(self) -> None:
        p = [Fraction(19, 20), Fraction(1, 20)]
        q = [Fraction(1, 2), Fraction(1, 2)]
        loss = [Fraction(1, 10), Fraction(9, 10)]
        for clip_m in (Fraction(2), Fraction(4), Fraction(6), Fraction(10)):
            res = clipped_iw_exact(p, q, loss, Fraction(1), clip_m)
            self.assertGreaterEqual(res.bias, Fraction(0))
            self.assertLessEqual(res.bias, res.bias_upper_bound)
            self.assertLessEqual(res.clipped_variance, res.clipped_second_moment)
            self.assertLessEqual(res.clipped_second_moment, res.second_moment_upper_bound)

        # Verify optimal threshold M* beats neighboring thresholds on the MSE envelope
        chi2_f = float(fin_chi2_exact(q, p))
        m_star, mse_star = optimal_clipped_iw_threshold(chi2_f, 1000)
        for factor in (0.5, 0.8, 1.25, 2.0):
            m_alt = m_star * factor
            mse_alt = ((1.0 + chi2_f) ** 2) / (16.0 * m_alt * m_alt) + m_alt / 1000.0
            self.assertLessEqual(mse_star, mse_alt + 1e-15)

        # Verify full TV / Pinsker / variance / Popoviciu hierarchy
        diff = abs(float(fin_mean_exact(q, loss) - fin_mean_exact(p, loss)))
        tv_f = float(fin_tv_exact(p, q))
        kl_f = fin_kl_float(q, p)
        var_f = float(fin_var_exact(p, loss))
        self.assertLessEqual(diff, tv_f)
        self.assertLessEqual(tv_f, math.sqrt(0.5 * kl_f))
        self.assertLessEqual(diff, math.sqrt(var_f * chi2_f))
        self.assertLessEqual(math.sqrt(var_f * chi2_f), 0.5 * math.sqrt(chi2_f))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            fin_chi2_exact([Fraction(1, 2), Fraction(1, 2)], [Fraction(1), Fraction(0)])
        with self.assertRaises(ValueError):
            active_anchoring_chi2_exact([Fraction(1)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            clipped_iw_exact([Fraction(1)], [Fraction(1)], [Fraction(2)], Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            optimal_clipped_iw_threshold(-0.1, 10)


if __name__ == "__main__":
    unittest.main()
