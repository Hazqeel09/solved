"""Exact unit tests for probabilistic consensus scoring and log-odds pooling (Entry 21)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

import mpmath

from solved.consensus_scoring import (
    bayes_prior_shift_exact,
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

        # Float sanity check (not a certificate; see the mpmath test): Chernoff ambiguity identity: KL(Q || P_log) = avg KL - C_w(P)
        self.assertAlmostEqual(
            rep.kl_q_log, rep.avg_kl_q_members - rep.chernoff_disagree, places=14
        )
        self.assertGreater(rep.chernoff_disagree, 0.0)
        self.assertLess(rep.chernoff_affinity, 1.0)
        # Float sanity check: pool comparison identity: KL(Q || P_lin) - KL(Q || P_log) = C_w - E_Q[delta]
        self.assertAlmostEqual(
            rep.kl_q_lin - rep.kl_q_log, rep.chernoff_disagree - rep.e_q_delta, places=14
        )
        # Here E_Q[delta] < C_w, so log-pool strictly dominates linear pool!
        self.assertLess(rep.kl_q_log, rep.kl_q_lin)

        # Float sanity check: Jeffreys symmetry; and the universal JSD <= H(w) ceiling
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
        # Float sanity check: additive logit shift
        shift = math.log((pi1 * (1.0 - pi0)) / (pi0 * (1.0 - pi1)))
        self.assertAlmostEqual(
            math.log(p1_high / (1.0 - p1_high)),
            math.log(p0_high / (1.0 - p0_high)) + shift,
            places=14,
        )

    def test_brier_score_matches_squared_error_over_outcomes(self) -> None:
        # Independent oracle: B(Q, R) = E_{y ~ Q} sum_x (1[x = y] - R(x))^2, by enumeration of y.
        rng = random.Random(5)
        for _ in range(100):
            k = rng.randint(1, 5)
            q = [Fraction(rng.randint(0, 6)) for _ in range(k)]
            r = [Fraction(rng.randint(0, 6)) for _ in range(k)]
            if sum(q) == 0 or sum(r) == 0:
                continue
            q = [x / sum(q) for x in q]
            r = [x / sum(r) for x in r]
            direct = sum(
                q[y] * sum((Fraction(int(x == y)) - r[x]) ** 2 for x in range(k)) for y in range(k)
            )
            self.assertEqual(expected_brier_exact(q, r), direct)
            self.assertGreaterEqual(direct, expected_brier_exact(q, q))
            self.assertEqual(direct == expected_brier_exact(q, q), q == r)

    def test_centroid_uniqueness_by_grid_search(self) -> None:
        # forward-KL average over Q is minimised exactly at P_log (value C_w), and the
        # reverse-KL average over R exactly at P_lin (value JSD_w); checked on a simplex grid.
        weights = [0.3, 0.7]
        preds = [[0.6, 0.3, 0.1], [0.2, 0.2, 0.6]]
        rep = compare_opinion_pools([1 / 3] * 3, weights, preds)

        def kl(a: list[float], b: list[float]) -> float:
            return sum(x * math.log(x / y) for x, y in zip(a, b, strict=True) if x > 0)

        n = 20
        best_fwd, best_rev = math.inf, math.inf
        for i in range(1, n):
            for j in range(1, n - i):
                g = [i / n, j / n, (n - i - j) / n]
                fwd = sum(w * kl(g, p) for w, p in zip(weights, preds, strict=True))
                rev = sum(w * kl(p, g) for w, p in zip(weights, preds, strict=True))
                best_fwd = min(best_fwd, fwd)
                best_rev = min(best_rev, rev)
                self.assertGreaterEqual(fwd, rep.chernoff_disagree - 1e-12)
                self.assertGreaterEqual(rev, rep.jsd_w - 1e-12)
        # the grid minima approach (but cannot go below) the closed-form minima
        self.assertLess(best_fwd - rep.chernoff_disagree, 0.05)
        self.assertLess(best_rev - rep.jsd_w, 0.05)
        # float sanity check: at P_log and P_lin the averages equal C_w and JSD_w
        fwd_at_log = sum(w * kl(rep.p_log, p) for w, p in zip(weights, preds, strict=True))
        rev_at_lin = sum(w * kl(p, rep.p_lin) for w, p in zip(weights, preds, strict=True))
        self.assertAlmostEqual(fwd_at_log, rep.chernoff_disagree, places=13)
        self.assertAlmostEqual(rev_at_lin, rep.jsd_w, places=13)

    def test_jsd_weight_entropy_ceiling_is_approached_not_attained(self) -> None:
        weights = [0.25, 0.75]
        previous = 0.0
        for eps in (1e-1, 1e-3, 1e-6):
            preds = [[1 - 2 * eps, eps, eps], [eps, 1 - 2 * eps, eps]]
            rep = compare_opinion_pools([1 / 3] * 3, weights, preds)
            self.assertLess(rep.jsd_w, rep.weight_entropy)  # strict for positive P_m
            self.assertGreater(rep.jsd_w, previous)
            previous = rep.jsd_w
        self.assertGreater(previous, rep.weight_entropy - 1e-4)

    def test_prior_shift_from_first_principles_and_auc_invariance(self) -> None:
        # Oracle: Bayes' rule on finite class-conditionals f0, f1; compare posterior at the target
        # prior computed from scratch with the odds-ratio recalibration of the source posterior.
        f1 = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)]
        f0 = [Fraction(4, 10), Fraction(3, 10), Fraction(2, 10), Fraction(1, 10)]
        for pi0, pi1 in itertools.product(
            (Fraction(1, 2), Fraction(1, 10), Fraction(9, 10)), repeat=2
        ):
            post0, post1 = [], []
            for a, b in zip(f1, f0, strict=True):
                post0.append(pi0 * a / (pi0 * a + (1 - pi0) * b))
                post1.append(pi1 * a / (pi1 * a + (1 - pi1) * b))
            for x in range(4):
                self.assertEqual(bayes_prior_shift_exact(post0[x], pi0, pi1), post1[x])
            self.assertEqual(
                sorted(range(4), key=lambda i: post0[i]), sorted(range(4), key=lambda i: post1[i])
            )
            # the float implementation agrees with the exact rational one
            self.assertAlmostEqual(
                bayes_prior_shift_recalibrate(float(post0[2]), float(pi0), float(pi1)),
                float(post1[2]),
                places=12,
            )
        with self.assertRaises(ValueError):
            bayes_prior_shift_exact(Fraction(0), Fraction(1, 2), Fraction(1, 2))

    @mpmath.workdps(60)
    def test_pool_identities_with_independent_high_precision_oracle(self) -> None:
        # Independent oracle: mpmath at 60 digits, computing every quantity from its definition
        # (not reusing compare_opinion_pools), rather than float round-off tolerances.
        mp = mpmath.mpf
        w = [mp(3) / 10, mp(7) / 10]
        preds = [[mp(6) / 10, mp(3) / 10, mp(1) / 10], [mp(1) / 5, mp(1) / 5, mp(3) / 5]]
        q = [mp(1) / 2, mp(1) / 4, mp(1) / 4]

        def kl(a, b):
            return sum(x * mpmath.log(x / y) for x, y in zip(a, b, strict=True))

        lin = [sum(wi * p[x] for wi, p in zip(w, preds, strict=True)) for x in range(3)]
        g = [mpmath.fprod(p[x] ** wi for wi, p in zip(w, preds, strict=True)) for x in range(3)]
        z = sum(g)
        c = -mpmath.log(z)
        log_pool = [gx / z for gx in g]
        delta = [mpmath.log(lin[x] / g[x]) for x in range(3)]
        eps = mpmath.mpf(10) ** -50
        avg = sum(wi * kl(q, p) for wi, p in zip(w, preds, strict=True))
        self.assertLess(abs(kl(q, log_pool) - (avg - c)), eps)
        self.assertLess(
            abs(kl(q, lin) - kl(q, log_pool) - (c - sum(q[x] * delta[x] for x in range(3)))), eps
        )
        jeffreys = kl(log_pool, lin) + kl(lin, log_pool)
        self.assertLess(
            abs(jeffreys - sum((lin[x] - log_pool[x]) * delta[x] for x in range(3))), eps
        )
        self.assertLess(
            abs(sum(wi * kl(log_pool, p) for wi, p in zip(w, preds, strict=True)) - c), eps
        )
        jsd = sum(wi * kl(p, lin) for wi, p in zip(w, preds, strict=True))
        h_w = -sum(wi * mpmath.log(wi) for wi in w)
        self.assertLessEqual(jsd, h_w)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            expected_brier_exact([Fraction(1)], [Fraction(1), Fraction(0)])
        with self.assertRaises(ValueError):
            compare_opinion_pools([0.5, 0.5], [0.0, 1.0], [[0.5, 0.5], [0.5, 0.5]])
        with self.assertRaises(ValueError):
            bayes_prior_shift_recalibrate(0.0, 0.5, 0.1)


if __name__ == "__main__":
    unittest.main()
