"""Tests for weighted conformal prediction under covariate shift (entry conformal-shift-barriers)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.conformal_shift import (
    evaluate_wcp_exact,
    extremal_trivial_weights,
    misspecified_wcp_bounds,
    normalize_weights,
    triviality_floor_bounds,
    wcp_coverage_by_enumeration,
    wcp_quantile_exact,
)


def _compositions(total: int, parts: int):
    """All ordered tuples of ``parts`` nonnegative integers summing to ``total``."""
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in _compositions(total - first, parts - 1):
            yield (first, *rest)


class ConformalShiftTests(unittest.TestCase):
    def test_exchangeable_and_weighted_coverage_sandwich(self) -> None:
        probs = [Fraction(1, 10)] * 10
        scores = [Fraction(i) for i in range(10)]
        alpha = Fraction(1, 5)
        rep = evaluate_wcp_exact(probs, scores, alpha)
        self.assertGreaterEqual(rep.coverage, 1 - alpha)
        self.assertLess(rep.coverage, 1 - alpha + Fraction(1, 10))
        self.assertEqual(rep.kish_ess, Fraction(10))
        self.assertEqual(rep.chi2_from_unif, Fraction(0))

        shifted = normalize_weights(
            [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(10)]
        )
        scores5 = [Fraction(10), Fraction(30), Fraction(20), Fraction(50), Fraction(40)]
        rep_s = evaluate_wcp_exact(shifted, scores5, Fraction(1, 5))
        self.assertGreaterEqual(rep_s.coverage, Fraction(4, 5))
        self.assertLess(rep_s.coverage, Fraction(4, 5) + rep_s.p_max)
        self.assertEqual(rep_s.kish_ess, Fraction(5) / (1 + rep_s.chi2_from_unif))

    def test_leave_one_out_equivalence_with_ties_by_brute_force(self) -> None:
        # s_k <= t*  <=>  sum_{j != k, s_j < s_k} p_j < 1 - alpha, including tied scores.
        rng = random.Random(7)
        for _ in range(200):
            n1 = rng.randint(1, 6)
            raw = [Fraction(rng.randint(0, 5)) for _ in range(n1)]
            if sum(raw) == 0:
                raw[0] = Fraction(1)
            probs = [r / sum(raw) for r in raw]
            scores = [Fraction(rng.randint(0, 3)) for _ in range(n1)]
            alpha = Fraction(rng.randint(1, 9), 10)
            tstar = wcp_quantile_exact(probs, scores, alpha)
            for k in range(n1):
                loo = sum(
                    (probs[j] for j in range(n1) if j != k and scores[j] < scores[k]),
                    Fraction(0),
                )
                self.assertEqual(scores[k] <= tstar, loo < 1 - alpha)

    def test_coverage_probability_by_full_enumeration(self) -> None:
        # Independent oracle: exact probability of coverage under covariate shift on a finite
        # covariate space, enumerating all m^(n+1) samples (calibration ~ P, test ~ Q).
        P = [Fraction(1, 2), Fraction(3, 10), Fraction(1, 5)]
        Q = [Fraction(1, 5), Fraction(3, 10), Fraction(1, 2)]
        scores = [Fraction(1), Fraction(2), Fraction(3)]
        for n in (0, 1, 2, 3, 4):
            for alpha in (Fraction(1, 10), Fraction(1, 5), Fraction(1, 2), Fraction(9, 10)):
                cov_shift = wcp_coverage_by_enumeration(P, Q, scores, n, alpha)
                cov_exch = wcp_coverage_by_enumeration(P, P, scores, n, alpha)
                # Tibshirani et al. 2019, Theorem 2 (and Vovk et al. for the exchangeable case)
                self.assertGreaterEqual(cov_shift, 1 - alpha)
                self.assertGreaterEqual(cov_exch, 1 - alpha)
                self.assertLessEqual(cov_shift, 1)

    def test_enumerated_coverage_equals_expected_pooled_coverage(self) -> None:
        # Weighted exchangeability: P(cover) = E_mu[ sum_{k: s_k <= t*} p_k ] with
        # mu(x_1..x_{n+1}) = prod P(x_i) * mean_k w(x_k). This ties the pooled quantity of the
        # Lean theorem (Cov_p(t*)) to the actual coverage probability, independently.
        P = [Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)]
        Q = [Fraction(1, 10), Fraction(3, 10), Fraction(3, 5)]
        scores = [Fraction(5), Fraction(1), Fraction(1)]  # includes ties between covariates
        w = [q / p for q, p in zip(Q, P, strict=True)]
        for n in (1, 2, 3):
            for alpha in (Fraction(1, 5), Fraction(2, 5)):
                direct = wcp_coverage_by_enumeration(P, Q, scores, n, alpha)
                pooled = Fraction(0)
                for xs in itertools.product(range(3), repeat=n + 1):
                    mu = Fraction(1)
                    for x in xs:
                        mu *= P[x]
                    mu *= sum(w[x] for x in xs) / (n + 1)
                    tw = sum(w[x] for x in xs)
                    probs = [w[x] / tw for x in xs]
                    sc = [scores[x] for x in xs]
                    ts = wcp_quantile_exact(probs, sc, alpha)
                    pooled += mu * sum((p for p, s in zip(probs, sc, strict=True) if s <= ts))
                self.assertEqual(direct, pooled)

    def test_uniform_distinct_scores_upper_sandwich_by_enumeration(self) -> None:
        # Exchangeable continuous-score limit: injective scores via distinct covariates and
        # uniform law give coverage in [1 - alpha, 1 - alpha + 1/(n+1)) only when n+1 draws are
        # distinct; here check the pooled statement on all-distinct score vectors directly.
        for n1 in range(1, 8):
            for num in range(1, 10):
                alpha = Fraction(num, 10)
                rep = evaluate_wcp_exact(
                    [Fraction(1, n1)] * n1, [Fraction(i) for i in range(n1)], alpha
                )
                self.assertGreaterEqual(rep.coverage, 1 - alpha)
                self.assertLess(rep.coverage, 1 - alpha + Fraction(1, n1))

    def test_quadratic_floor_vs_user_counterexample_to_old_floor(self) -> None:
        # alpha = 1/10, n_eff = 5: any weights have trivial mass >= 0.370 (old linear floor 0.111)
        alpha, neff = Fraction(1, 10), Fraction(5)
        lo, hi = triviality_floor_bounds(alpha, neff)
        self.assertGreater(lo, Fraction(37, 100))
        self.assertLess(hi, Fraction(371, 1000))
        linear = (1 - alpha * neff) / ((1 - alpha) * neff)
        self.assertEqual(linear, Fraction(1, 9))
        self.assertGreater(lo, linear)

    def test_floor_holds_for_every_small_weight_vector_and_is_attained(self) -> None:
        # Brute force: all weight vectors with denominator 24 on up to 5 atoms.
        alpha_list = [Fraction(1, 10), Fraction(1, 6), Fraction(1, 4)]
        denom = 24
        for atoms in (2, 3, 4, 5):
            for comp in _compositions(denom, atoms):
                probs = [Fraction(c, denom) for c in comp]
                sum_sq = sum(p * p for p in probs)
                neff = 1 / sum_sq
                for alpha in alpha_list:
                    if not alpha * neff < 1:
                        continue
                    mass = sum((p for p in probs if p > alpha), Fraction(0))
                    lo, hi = triviality_floor_bounds(alpha, neff)
                    linear = (1 - alpha * neff) / ((1 - alpha) * neff)
                    self.assertGreaterEqual(mass, lo)
                    self.assertGreaterEqual(hi, linear)
                    if neff > 1:
                        self.assertGreater(hi, linear)
                    big = [p for p in probs if p > alpha]
                    small = [p for p in probs if 0 < p <= alpha]
                    extremal = len(big) == 1 and all(p == alpha for p in small)
                    # the floor is met (up to the integer-sqrt enclosure) exactly on the
                    # extremal family: one atom above alpha, every other positive atom = alpha
                    self.assertEqual(extremal, lo <= mass <= hi)

    def test_extremal_weights_attain_floor(self) -> None:
        for alpha in (Fraction(1, 10), Fraction(1, 7), Fraction(1, 3)):
            for j in range(0, 10):
                if not alpha < 1 - j * alpha:
                    continue
                probs = extremal_trivial_weights(alpha, j)
                self.assertEqual(sum(probs), 1)
                neff = 1 / sum(p * p for p in probs)
                self.assertLess(alpha * neff, 1)
                mass = sum((p for p in probs if p > alpha), Fraction(0))
                self.assertEqual(mass, 1 - j * alpha)
                lo, hi = triviality_floor_bounds(alpha, neff)
                self.assertLessEqual(lo, mass)
                self.assertLessEqual(mass, hi)
                self.assertLess(hi - lo, Fraction(1, 10**11))
        # worked example: alpha = 1/10, weights (1/2, 1/10 x 5): floor = 1/2 exactly
        probs = extremal_trivial_weights(Fraction(1, 10), 5)
        self.assertEqual(probs, [Fraction(1, 2)] + [Fraction(1, 10)] * 5)
        lo, hi = triviality_floor_bounds(Fraction(1, 10), Fraction(10, 3))
        self.assertLessEqual(lo, Fraction(1, 2))
        self.assertGreaterEqual(hi, Fraction(1, 2))

    def test_quadratic_floor_equals_linear_only_for_point_mass(self) -> None:
        alpha = Fraction(1, 5)
        lo, hi = triviality_floor_bounds(alpha, Fraction(1))
        self.assertEqual(lo, Fraction(1))  # point mass: both floors equal 1
        self.assertLessEqual(hi - lo, Fraction(1, 10**11))
        for neff in (Fraction(101, 100), Fraction(3, 2), Fraction(4)):
            linear = (1 - alpha * neff) / ((1 - alpha) * neff)
            lo, _ = triviality_floor_bounds(alpha, neff)
            self.assertGreater(lo, linear)

    def test_floor_is_not_always_attained(self) -> None:
        # a vector whose trivial mass strictly exceeds the floor (floor is not tight everywhere)
        probs = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        alpha = Fraction(1, 5)
        neff = 1 / sum(p * p for p in probs)
        lo, hi = triviality_floor_bounds(alpha, neff)
        mass = sum((p for p in probs if p > alpha), Fraction(0))
        self.assertEqual(mass, 1)
        self.assertLess(hi, mass)

    def test_kish_ess_triviality_mass_and_sufficiency(self) -> None:
        probs = [Fraction(1, 2)] + [Fraction(1, 10)] * 5
        scores = [Fraction(i) for i in range(6)]
        alpha = Fraction(1, 10)
        rep = evaluate_wcp_exact(probs, scores, alpha)
        self.assertEqual(rep.kish_ess, Fraction(10, 3))
        self.assertLessEqual(Fraction(1, 1) / rep.kish_ess, rep.p_max)
        self.assertLessEqual(float(rep.p_max), 1.0 / math.sqrt(float(rep.kish_ess)))
        self.assertEqual(rep.linear_floor, Fraction(2, 9))
        self.assertEqual(rep.trivial_mass, Fraction(1, 2))
        self.assertGreaterEqual(rep.trivial_mass, rep.quadratic_floor_lo)
        self.assertLessEqual(rep.quadratic_floor_lo, rep.quadratic_floor_hi)
        probs_big = [Fraction(1, 25)] * 25
        rep_big = evaluate_wcp_exact(probs_big, [Fraction(i) for i in range(25)], Fraction(1, 5))
        self.assertEqual(rep_big.kish_ess, Fraction(25))
        self.assertEqual(rep_big.trivial_mass, Fraction(0))
        self.assertEqual(rep_big.quadratic_floor_hi, Fraction(0))
        self.assertLessEqual(rep_big.p_max, Fraction(1, 5))

    def test_triviality_iff_by_brute_force(self) -> None:
        # test point k yields the whole line iff p_k > alpha (scan all candidate test scores)
        rng = random.Random(3)
        for _ in range(100):
            n1 = rng.randint(2, 6)
            raw = [Fraction(rng.randint(1, 9)) for _ in range(n1)]
            probs = [r / sum(raw) for r in raw]
            scores = [Fraction(rng.randint(0, 4)) for _ in range(n1)]
            alpha = Fraction(rng.randint(1, 8), 10)
            candidates = sorted(set(scores)) + [max(scores) + 1]
            for k in range(n1):
                accepts_all = all(
                    sum((probs[j] for j in range(n1) if j != k and scores[j] < r), Fraction(0))
                    < 1 - alpha
                    for r in candidates
                )
                self.assertEqual(accepts_all, probs[k] > alpha)

    def test_weight_misspecification_tv_pinsker_and_bh_floors(self) -> None:
        p_true = normalize_weights(
            [Fraction(1), Fraction(1), Fraction(2), Fraction(6), Fraction(10)]
        )
        p_hat = normalize_weights([Fraction(2), Fraction(2), Fraction(3), Fraction(5), Fraction(8)])
        scores = [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)]
        alpha = Fraction(1, 5)
        cov, tv_floor, pinsker_floor, bh_floor = misspecified_wcp_bounds(
            p_true, p_hat, scores, alpha
        )
        self.assertGreaterEqual(cov, tv_floor)  # exact
        # float sanity checks only (not certificates)
        self.assertGreaterEqual(float(cov), pinsker_floor)
        self.assertGreaterEqual(float(cov), bh_floor)
        self.assertGreaterEqual(float(tv_floor), pinsker_floor - 1e-12)
        self.assertGreaterEqual(float(tv_floor), bh_floor - 1e-12)

    def test_random_misspecification_property(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            n1 = rng.randint(2, 6)
            p = normalize_weights([Fraction(rng.randint(1, 9)) for _ in range(n1)])
            ph = normalize_weights([Fraction(rng.randint(1, 9)) for _ in range(n1)])
            sc = [Fraction(rng.randint(0, 5)) for _ in range(n1)]
            alpha = Fraction(rng.randint(1, 9), 10)
            cov, tv_floor, _, _ = misspecified_wcp_bounds(p, ph, sc, alpha)
            self.assertGreaterEqual(cov, tv_floor)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            normalize_weights([Fraction(1), Fraction(0)])
        with self.assertRaises(ValueError):
            evaluate_wcp_exact(
                [Fraction(1, 2), Fraction(1, 3)], [Fraction(1), Fraction(2)], Fraction(1, 5)
            )
        with self.assertRaises(ValueError):
            evaluate_wcp_exact([Fraction(1)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            misspecified_wcp_bounds([Fraction(1)], [Fraction(0)], [Fraction(1)], Fraction(1, 5))
        with self.assertRaises(ValueError):
            triviality_floor_bounds(Fraction(1), Fraction(5))
        with self.assertRaises(ValueError):
            extremal_trivial_weights(Fraction(1, 10), 9)
        with self.assertRaises(ValueError):
            wcp_coverage_by_enumeration(
                [Fraction(1)], [Fraction(1, 2)], [Fraction(0)], 1, Fraction(1, 5)
            )
        with self.assertRaises(ValueError):
            wcp_coverage_by_enumeration(
                [Fraction(0), Fraction(1)],
                [Fraction(1, 2)] * 2,
                [Fraction(0)] * 2,
                1,
                Fraction(1, 5),
            )


if __name__ == "__main__":
    unittest.main()
