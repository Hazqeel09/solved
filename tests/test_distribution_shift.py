"""Exact rational and numerical unit tests for solved.distribution_shift."""

from __future__ import annotations

import itertools
import math
import random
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
        # Any other hypothesis must have joint risk >= floor and obey the TV domain-adaptation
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


class BruteForceOracleTests(unittest.TestCase):
    """Exhaustive / enumerative oracles on small finite spaces (exact Fractions)."""

    @staticmethod
    def _rand_pmf(rng: random.Random, n: int) -> list[Fraction]:
        w = [rng.randint(0, 6) for _ in range(n)]
        if sum(w) == 0:
            w[0] = 1
        s = sum(w)
        return [Fraction(x, s) for x in w]

    def test_tv_equals_max_over_events_and_over_01_losses(self) -> None:
        rng = random.Random(20261206)
        for _ in range(60):
            n = rng.randint(1, 5)
            p, q = self._rand_pmf(rng, n), self._rand_pmf(rng, n)
            best_event = max(
                sum(q[i] - p[i] for i in range(n) if mask >> i & 1) for mask in range(1 << n)
            )
            self.assertEqual(best_event, fin_tv_exact(p, q))
            # sup over losses in [0,1] of E_q l - E_p l is attained at a 0-1 loss.
            self.assertEqual(
                best_event,
                max(
                    fin_mean_exact(q, loss) - fin_mean_exact(p, loss)
                    for loss in itertools.product((0, 1), repeat=n)
                ),
            )

    def test_covariate_shift_constant_one_is_attained(self) -> None:
        rng = random.Random(7)
        for _ in range(40):
            n = rng.randint(2, 5)
            p, q = self._rand_pmf(rng, n), self._rand_pmf(rng, n)
            tv = fin_tv_exact(p, q)
            h = [1 if p[i] <= q[i] else 0 for i in range(n)]
            risk_q = sum(q[i] * h[i] for i in range(n))  # f = 0, loss |h - f|
            risk_p = sum(p[i] * h[i] for i in range(n))
            self.assertEqual(risk_q, risk_p + tv)

    def test_genuine_ben_david_hdh_bound_exhaustive(self) -> None:
        # Finite class H of {0,1}-valued hypotheses on a 3-point space, all labelings fP, fQ.
        rng = random.Random(1995)
        funcs = list(itertools.product((0, 1), repeat=3))

        def dis(m: list[Fraction], g: tuple, g2: tuple) -> Fraction:
            return sum((m[i] for i in range(3) if g[i] != g2[i]), Fraction(0))

        for _ in range(12):
            p, q = self._rand_pmf(rng, 3), self._rand_pmf(rng, 3)
            H = rng.sample(funcs, rng.randint(1, 5))
            half_d = max(abs(dis(q, a, b) - dis(p, a, b)) for a in H for b in H)
            for fP in funcs:
                for fQ in funcs:
                    for h in H:
                        for hs in H:
                            lhs = dis(q, h, fQ)
                            rhs = dis(p, h, fP) + half_d + dis(p, hs, fP) + dis(q, hs, fQ)
                            self.assertLessEqual(lhs, rhs)

    def test_concept_drift_floor_by_exhaustive_minimization(self) -> None:
        rng = random.Random(99)
        for _ in range(30):
            n = 3
            p, q = self._rand_pmf(rng, n), self._rand_pmf(rng, n)
            fp = [rng.randint(0, 2) for _ in range(n)]
            fq = [rng.randint(0, 2) for _ in range(n)]
            best = min(
                sum(p[i] * abs(h[i] - fp[i]) + q[i] * abs(h[i] - fq[i]) for i in range(n))
                for h in itertools.product(range(3), repeat=n)
            )
            floor, _ = concept_drift_floor_exact(p, q, fp, fq)
            self.assertEqual(best, floor)

    def test_chi2_by_definition_and_anchoring_cap_by_scan(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            n = rng.randint(2, 5)
            p, q = self._rand_pmf(rng, n), self._rand_pmf(rng, n)
            for lam in (Fraction(1, 10), Fraction(1, 2), Fraction(9, 10), Fraction(1)):
                m = [(1 - lam) * a + lam * b for a, b in zip(p, q)]
                chi2 = sum(
                    (b - a) ** 2 / a for a, b in zip(m, q) if a > 0
                )  # a = 0 implies b = 0 since lam > 0
                self.assertLessEqual(chi2, (1 - lam) / lam)
                if lam < 1 and all(a * b == 0 for a, b in zip(p, q)):
                    self.assertEqual(chi2, (1 - lam) / lam)
        # Equality branch, reached deterministically: disjoint supports give equality ...
        p, q = (
            [Fraction(1, 2), Fraction(1, 2), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
        )
        for lam in (Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)):
            m = [(1 - lam) * a + lam * b for a, b in zip(p, q)]
            self.assertEqual(sum((b - a) ** 2 / a for a, b in zip(m, q)), (1 - lam) / lam)
        # ... and overlapping supports give strict inequality.
        p, q = [Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 4), Fraction(3, 4)]
        lam = Fraction(1, 2)
        m = [(1 - lam) * a + lam * b for a, b in zip(p, q)]
        self.assertLess(sum((b - a) ** 2 / a for a, b in zip(m, q)), (1 - lam) / lam)

    def test_clipped_bias_bound_by_direct_computation(self) -> None:
        rng = random.Random(11)
        for _ in range(60):
            n = rng.randint(2, 5)
            p = [Fraction(rng.randint(1, 6)) for _ in range(n)]
            p = [x / sum(p) for x in p]
            q = self._rand_pmf(rng, n)
            loss = [Fraction(rng.randint(0, 8), 8) for _ in range(n)]
            M = Fraction(rng.randint(1, 12), 2)
            wM = [min(q[i] / p[i], M) for i in range(n)]
            bias = sum(q[i] * loss[i] for i in range(n)) - sum(
                p[i] * wM[i] * loss[i] for i in range(n)
            )
            chi2 = sum(q[i] ** 2 / p[i] for i in range(n)) - 1
            self.assertGreaterEqual(bias, 0)
            self.assertLessEqual(bias, Fraction(1) / (4 * M) * (1 + chi2))
            self.assertLessEqual(sum(p[i] * (wM[i] * loss[i]) ** 2 for i in range(n)), M)


if __name__ == "__main__":
    unittest.main()
