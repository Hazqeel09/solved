"""Exact unit tests for probabilistic consensus scoring and log-odds pooling (Entry 21)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.consensus_scoring import (
    bayes_prior_shift_recalibrate,
    brier_ambiguity_exact,
    compare_opinion_pools,
    expected_brier_exact,
)


class ConsensusScoringTests(unittest.TestCase):
    def test_brier_strict_propriety_and_exact_ambiguity_decomposition(self) -> None:
        q = [Fraction(1, 2), Fraction(3, 10), Fraction(1, 5)]
        p1 = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)]
        p2 = [Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)]
        p3 = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        weights = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]

        # Strict propriety: B(Q, R) - B(Q, Q) = sum (Q_x - R_x)^2
        b_qq = expected_brier_exact(q, q)
        b_qp1 = expected_brier_exact(q, p1)
        self.assertEqual(b_qp1 - b_qq, sum((qx - px) ** 2 for qx, px in zip(q, p1, strict=True)))
        self.assertGreater(b_qp1, b_qq)

        # Exact Krogh-Vedelsby ambiguity decomposition
        b_lin, b_avg, amb = brier_ambiguity_exact(q, weights, [p1, p2, p3])
        self.assertEqual(b_lin, b_avg - amb)
        self.assertGreater(amb, 0)
        self.assertLess(b_lin, b_avg)

    def test_logpool_chernoff_ambiguity_and_lin_vs_log_gap(self) -> None:
        weights = [0.5, 0.5]
        # Two diverse predictors that agree on outcome 0 (true outcome) and disagree on outcomes 1, 2
        p1 = [0.6, 0.35, 0.05]
        p2 = [0.6, 0.05, 0.35]
        q_agree = [0.9, 0.05, 0.05]
        rep = compare_opinion_pools(q_agree, weights, [p1, p2])

        # Exact Chernoff ambiguity identity: KL(Q || P_log) = avg KL - C_w(P)
        self.assertAlmostEqual(
            rep.kl_q_log, rep.avg_kl_q_members - rep.chernoff_disagree, places=14
        )
        self.assertGreater(rep.chernoff_disagree, 0.0)
        self.assertLess(rep.chernoff_affinity, 1.0)
        # Exact pool comparison identity: KL(Q || P_lin) - KL(Q || P_log) = C_w - E_Q[delta]
        self.assertAlmostEqual(
            rep.kl_q_lin - rep.kl_q_log, rep.chernoff_disagree - rep.e_q_delta, places=14
        )
        # Here E_Q[delta] < C_w, so log-pool strictly dominates linear pool!
        self.assertLess(rep.kl_q_log, rep.kl_q_lin)

        # Exact Jeffreys disagreement symmetry & universal JSD <= H(w) ceiling
        self.assertAlmostEqual(rep.jeffreys_lin_log, rep.e_lin_delta - rep.e_log_delta, places=14)
        self.assertLessEqual(rep.jsd_w, rep.weight_entropy)

        # Support-veto regime where linear pool strictly dominates log-pool:
        # outcome 1 has high true probability, but predictor 2 assigns tiny 0.001
        q_veto = [0.1, 0.85, 0.05]
        rep_v = compare_opinion_pools(q_veto, weights, [[0.4, 0.5, 0.1], [0.4, 0.001, 0.599]])
        self.assertGreater(rep_v.e_q_delta, rep_v.chernoff_disagree)
        self.assertLess(rep_v.kl_q_lin, rep_v.kl_q_log)

    def test_bayes_prior_shift_recalibration_and_order_invariance(self) -> None:
        pi0, pi1 = 0.5, 0.02
        p0_low, p0_high = 0.4, 0.85
        p1_low = bayes_prior_shift_recalibrate(p0_low, pi0, pi1)
        p1_high = bayes_prior_shift_recalibrate(p0_high, pi0, pi1)
        self.assertLess(p1_low, p1_high)
        # Exact additive logit shift
        shift = math.log((pi1 * (1.0 - pi0)) / (pi0 * (1.0 - pi1)))
        self.assertAlmostEqual(
            math.log(p1_high / (1.0 - p1_high)),
            math.log(p0_high / (1.0 - p0_high)) + shift,
            places=14,
        )

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            expected_brier_exact([Fraction(1)], [Fraction(1), Fraction(0)])
        with self.assertRaises(ValueError):
            compare_opinion_pools([0.5, 0.5], [0.0, 1.0], [[0.5, 0.5], [0.5, 0.5]])
        with self.assertRaises(ValueError):
            bayes_prior_shift_recalibrate(0.0, 0.5, 0.1)


if __name__ == "__main__":
    unittest.main()
