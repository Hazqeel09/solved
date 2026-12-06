"""Exact, adversarial, and quadrature checks for results/separability-ceiling/PROOF.md."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.separability import (
    bedroc_ceiling,
    bedroc_ceiling_iv,
    bedroc_from_curve_iv,
    bedroc_normalisers_closed_form_iv,
    boltzmann_recall_iv,
    construction_auc,
    discrete_auc,
    discrete_tv,
    enrichment_factor_ceiling,
    enrichment_factor_ceiling_exact,
    fraction_recall_vertices,
    naive_ceiling,
    pr_auc_from_vertices,
    pr_auc_lower,
    pr_auc_lower_exact,
    pr_auc_upper,
    pr_auc_upper_iv,
    roc_area_from_vertices,
    roc_vertices,
    tv_auc_ceiling,
    tv_auc_ceiling_exact,
    tv_auc_lower,
    tv_ceiling_iv,
)


class SeparabilityCeilingTests(unittest.TestCase):
    def test_roc_auc_endpoints_and_monotonicity(self) -> None:
        self.assertEqual(tv_auc_ceiling_exact(Fraction(0)), Fraction(1, 2))
        self.assertEqual(tv_auc_ceiling_exact(Fraction(1)), Fraction(1))
        self.assertAlmostEqual(tv_auc_lower(0.0), 0.5, delta=1e-12)
        self.assertAlmostEqual(tv_auc_lower(1.0), 1.0, delta=1e-12)
        values = [tv_auc_ceiling_exact(Fraction(d, 20)) for d in range(21)]
        self.assertTrue(all(b >= a for a, b in zip(values[:-1], values[1:], strict=True)))

    def test_three_point_construction_exact_attainment_and_naive_refutation(self) -> None:
        for num in range(21):
            d = Fraction(num, 20)
            p = [Fraction(0), Fraction(1) - d, d]
            q = [d, Fraction(1) - d, Fraction(0)]
            s = [Fraction(0), Fraction(1), Fraction(2)]
            self.assertEqual(discrete_tv(p, q), d)
            self.assertEqual(discrete_auc(p, q, s), tv_auc_ceiling_exact(d))
            self.assertAlmostEqual(
                construction_auc(float(d)), tv_auc_ceiling(float(d)), delta=1e-12
            )
        # Naive bound (1 + d)/2 is the lower bound on optimal AUC, not an upper bound.
        self.assertEqual(tv_auc_ceiling_exact(Fraction(1, 2)), Fraction(7, 8))
        self.assertAlmostEqual(naive_ceiling(0.5), 0.75, delta=1e-12)
        self.assertGreater(construction_auc(0.5), naive_ceiling(0.5))

    def test_discrete_roc_auc_ceiling_on_random_exact_distributions(self) -> None:
        rng = random.Random(2026)
        for _ in range(300):
            k = rng.randint(2, 8)
            raw_p = [rng.randint(0, 20) for _ in range(k)]
            raw_q = [rng.randint(0, 20) for _ in range(k)]
            if sum(raw_p) == 0:
                raw_p[0] = 1
            if sum(raw_q) == 0:
                raw_q[0] = 1
            sp, sq = sum(raw_p), sum(raw_q)
            p = [Fraction(x, sp) for x in raw_p]
            q = [Fraction(y, sq) for y in raw_q]
            # Test both random scores (with ties) and likelihood-ratio optimal score.
            scores_rand = [Fraction(rng.randint(0, 4)) for _ in range(k)]
            delta = discrete_tv(p, q)
            ceil = tv_auc_ceiling_exact(delta)
            self.assertLessEqual(discrete_auc(p, q, scores_rand), ceil)
            # Likelihood-ratio ordering (put q_i == 0 at top)
            lr_scores = [
                Fraction(10**9) if qy == 0 else px / qy for px, qy in zip(p, q, strict=True)
            ]
            auc_opt = discrete_auc(p, q, lr_scores)
            self.assertGreaterEqual(auc_opt, Fraction(1, 2) + delta / 2)
            self.assertLessEqual(auc_opt, ceil)

    def test_pr_auc_envelope_bounds_float_sanity_non_certificate(self) -> None:
        for pi in (0.01, 0.05, 0.2, 0.5, 0.9):
            self.assertAlmostEqual(pr_auc_lower(pi, 0.0), pi, delta=1e-12)
            self.assertAlmostEqual(pr_auc_upper(pi, 0.0), pi, delta=1e-12)
            self.assertAlmostEqual(pr_auc_lower(pi, 1.0), 1.0, delta=1e-12)
            self.assertAlmostEqual(pr_auc_upper(pi, 1.0), 1.0, delta=1e-12)
            self.assertEqual(pr_auc_lower_exact(Fraction(1, 20), Fraction(1, 5)), Fraction(5, 81))

        # Check two-segment convex ROC curves across all corners r0 in [delta, 1]
        n_grid = 2000
        for pi in (0.02, 0.05, 0.25, 0.6):
            for delta in (0.05, 0.2, 0.5, 0.85):
                lo = pr_auc_lower(pi, delta)
                hi = pr_auc_upper(pi, delta)
                self.assertTrue(pi < lo < hi < 1.0)
                for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
                    r0 = delta + frac * (1.0 - delta)
                    acc = 0.0
                    secant_acc = 0.0
                    for j in range(n_grid):
                        r = (j + 0.5) / n_grid
                        if r <= r0:
                            t = ((r0 - delta) / r0) * r if r0 > 0 else 0.0
                        else:
                            t = (r0 - delta) + ((1.0 - r0 + delta) / (1.0 - r0)) * (r - r0)
                        acc += (pi * r) / (pi * r + (1.0 - pi) * t)
                        secant_acc += t / r
                    pr_val = acc / n_grid
                    self.assertLessEqual(secant_acc / n_grid, 1.0 - delta + 1e-3)
                    self.assertGreaterEqual(pr_val, lo - 1e-3)
                    self.assertLessEqual(pr_val, hi + 1e-3)

    def test_enrichment_factor_ceiling_exact_and_attainable_on_abstract_curve(self) -> None:
        for pi_n in (1, 5, 20, 50):
            pi = Fraction(pi_n, 100)
            for d_n in (0, 10, 20, 50, 100):
                delta = Fraction(d_n, 100)
                for chi_n in (1, 5, 10, 50, 100):
                    chi = Fraction(chi_n, 100)
                    ef_max = enrichment_factor_ceiling_exact(pi, delta, chi)
                    r = min(Fraction(1), chi / pi, chi + (Fraction(1) - pi) * delta)
                    t = (chi - pi * r) / (Fraction(1) - pi)
                    self.assertTrue(Fraction(0) <= t <= Fraction(1))
                    self.assertTrue(Fraction(0) <= r <= Fraction(1))
                    self.assertLessEqual(r - t, delta)
                    self.assertEqual(pi * r + (Fraction(1) - pi) * t, chi)
                    self.assertEqual(r / chi, ef_max)
                    self.assertTrue(
                        math.isclose(
                            enrichment_factor_ceiling(float(pi), float(delta), float(chi)),
                            float(ef_max),
                            rel_tol=1e-12,
                            abs_tol=0.0,
                        )
                    )

    def test_bedroc_ceiling_float_sanity_non_certificate(self) -> None:
        for pi in (0.05, 0.2, 0.5, 0.8):
            for delta in (0.0, 0.1, 0.2, 0.5, 0.8, 1.0):
                self.assertAlmostEqual(
                    bedroc_ceiling(1e-5, pi, delta), tv_auc_ceiling(delta), delta=1e-4
                )
                b20 = bedroc_ceiling(20.0, pi, delta)
                self.assertTrue(0.0 <= b20 <= 1.0 + 1e-12)
            self.assertAlmostEqual(bedroc_ceiling(20.0, pi, 1.0), 1.0, delta=1e-12)
        self.assertAlmostEqual(bedroc_ceiling(20.0, 0.05, 0.10), 0.2221, delta=1e-4)
        self.assertAlmostEqual(bedroc_ceiling(20.0, 0.05, 0.20), 0.3515, delta=1e-4)
        self.assertAlmostEqual(bedroc_ceiling(20.0, 0.05, 0.50), 0.6704, delta=1e-4)

    def test_worked_table_values_float_non_certificate(self) -> None:
        self.assertAlmostEqual(pr_auc_lower(0.05, 0.10), 0.0552, delta=1e-4)
        self.assertAlmostEqual(pr_auc_upper(0.05, 0.10), 0.1697, delta=1e-4)
        self.assertAlmostEqual(pr_auc_lower(0.05, 0.20), 0.0617, delta=1e-4)
        self.assertAlmostEqual(pr_auc_upper(0.05, 0.20), 0.2817, delta=1e-4)
        self.assertAlmostEqual(enrichment_factor_ceiling(0.05, 0.10, 0.05), 2.90, delta=1e-12)
        self.assertAlmostEqual(enrichment_factor_ceiling(0.05, 0.20, 0.05), 4.80, delta=1e-12)
        self.assertAlmostEqual(enrichment_factor_ceiling(0.05, 0.50, 0.05), 10.50, delta=1e-12)
        self.assertAlmostEqual(enrichment_factor_ceiling(0.20, 0.20, 0.05), 4.20, delta=1e-12)

    def test_invalid_inputs_rejected(self) -> None:
        for bad in (-0.01, 1.01):
            with self.assertRaises(ValueError):
                tv_auc_ceiling(bad)
            with self.assertRaises(ValueError):
                pr_auc_upper(0.5, bad)
        for bad_pi in (0.0, 1.0, -0.1, 1.2):
            with self.assertRaises(ValueError):
                pr_auc_lower(bad_pi, 0.2)
            with self.assertRaises(ValueError):
                enrichment_factor_ceiling(bad_pi, 0.2, 0.1)
        with self.assertRaises(ValueError):
            bedroc_ceiling(0.0, 0.1, 0.2)
        with self.assertRaises(ValueError):
            enrichment_factor_ceiling(0.1, 0.2, 0.0)
        self.assertTrue(math.isfinite(bedroc_ceiling(5.0, 0.1, 0.3)))


def _rand_pair(rng: random.Random, k: int, zeros: bool = True):
    raw_p = [rng.randint(0, 9) for _ in range(k)]
    raw_q = [rng.randint(0, 9) for _ in range(k)]
    if sum(raw_p) == 0:
        raw_p[0] = 1
    if sum(raw_q) == 0:
        raw_q[-1] = 1
    p = [Fraction(x, sum(raw_p)) for x in raw_p]
    q = [Fraction(y, sum(raw_q)) for y in raw_q]
    return p, q


def _lr_scores(p, q):
    big = Fraction(10**9)
    return [big if qy == 0 else px / qy for px, qy in zip(p, q, strict=True)]


def _le(x, y) -> bool:
    """Interval comparison that is not refuted: lower end of x <= upper end of y."""
    return x.a <= y.b


class ScoreCurveOracleTests(unittest.TestCase):
    """Independent oracle: the actual ROC / recall curves of scores on finite distributions."""

    def test_roc_area_of_polyline_equals_mann_whitney(self) -> None:
        rng = random.Random(1)
        for _ in range(200):
            k = rng.randint(1, 7)
            p, q = _rand_pair(rng, k)
            scores = [Fraction(rng.randint(0, 3)) for _ in range(k)]
            verts = roc_vertices(p, q, scores)
            self.assertEqual(verts[-1], (Fraction(1), Fraction(1)))
            self.assertEqual(roc_area_from_vertices(verts), discrete_auc(p, q, scores))

    def test_every_polyline_vertex_and_segment_point_is_tv_feasible(self) -> None:
        """Link oracle: r - t <= TV at all vertices and (by linearity) along the interpolation."""
        rng = random.Random(2)
        for _ in range(200):
            k = rng.randint(1, 7)
            p, q = _rand_pair(rng, k)
            scores = [Fraction(rng.randint(0, 4)) for _ in range(k)]
            delta = discrete_tv(p, q)
            for t, r in roc_vertices(p, q, scores):
                self.assertLessEqual(r - t, delta)

    def test_optimal_score_attains_tv_at_a_vertex_and_curve_is_convex(self) -> None:
        rng = random.Random(3)
        for _ in range(200):
            k = rng.randint(2, 7)
            p, q = _rand_pair(rng, k)
            verts = roc_vertices(p, q, _lr_scores(p, q))
            delta = discrete_tv(p, q)
            self.assertEqual(max(r - t for t, r in verts), delta)
            # slopes dt/dr non-decreasing (convex t(r))
            slopes = [
                (t1 - t0) / (r1 - r0)
                for (t0, r0), (t1, r1) in zip(verts, verts[1:], strict=False)
                if r1 > r0
            ]
            self.assertEqual(slopes, sorted(slopes))

    def test_all_subsets_respect_enrichment_ceiling(self) -> None:
        """Brute force over every subset (test) of a finite space: r/chi <= EF ceiling."""
        rng = random.Random(4)
        for _ in range(60):
            k = rng.randint(1, 6)
            p, q = _rand_pair(rng, k)
            delta = discrete_tv(p, q)
            for pi in (Fraction(1, 20), Fraction(1, 4), Fraction(3, 5)):
                for mask in range(1 << k):
                    r = sum((p[i] for i in range(k) if mask >> i & 1), Fraction(0))
                    t = sum((q[i] for i in range(k) if mask >> i & 1), Fraction(0))
                    chi = pi * r + (1 - pi) * t
                    if chi == 0:
                        continue
                    self.assertLessEqual(r / chi, enrichment_factor_ceiling_exact(pi, delta, chi))

    def test_enrichment_ceiling_attained_by_two_atom_distribution(self) -> None:
        """Case r = chi + (1-pi) delta binding: two atoms with TV = delta realise the ceiling."""
        pi, delta, chi = Fraction(1, 5), Fraction(3, 10), Fraction(1, 2)
        r = chi + (1 - pi) * delta
        t = (chi - pi * r) / (1 - pi)
        self.assertEqual(r - t, delta)
        p, q = [r, 1 - r], [t, 1 - t]
        self.assertEqual(discrete_tv(p, q), delta)
        self.assertEqual(r / chi, enrichment_factor_ceiling_exact(pi, delta, chi))

    def test_pr_auc_upper_envelope_for_every_score_and_lower_for_optimal(self) -> None:
        rng = random.Random(5)
        checked = 0
        for _ in range(150):
            k = rng.randint(2, 6)
            p, q = _rand_pair(rng, k)
            delta = discrete_tv(p, q)
            if delta == 0:
                continue
            for pi in (Fraction(1, 20), Fraction(1, 3), Fraction(4, 5)):
                rand_scores = [Fraction(rng.randint(0, 3)) for _ in range(k)]
                upper = pr_auc_upper_iv(pi, delta)
                self.assertTrue(
                    _le(pr_auc_from_vertices(pi, roc_vertices(p, q, rand_scores)), upper)
                )
                opt = pr_auc_from_vertices(pi, roc_vertices(p, q, _lr_scores(p, q)))
                self.assertTrue(_le(opt, upper))
                lower = iv.mpf((pi / (1 - (1 - pi) * delta)).numerator) / (
                    (pi / (1 - (1 - pi) * delta)).denominator
                )
                self.assertTrue(_le(lower, opt))
                checked += 1
        self.assertGreater(checked, 100)

    def test_pr_auc_lower_attained_by_two_point_law(self) -> None:
        """P = (0, 1), Q = (delta, 1 - delta): the ROC curve is t = (1 - delta) r."""
        for delta in (Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)):
            p, q = [Fraction(0), Fraction(1)], [delta, 1 - delta]
            verts = roc_vertices(p, q, [Fraction(0), Fraction(1)])
            self.assertEqual(verts, [(0, 0), (1 - delta, 1), (1, 1)])
            self.assertEqual(discrete_tv(p, q), delta)
            for pi in (Fraction(1, 20), Fraction(2, 5)):
                got = pr_auc_from_vertices(pi, verts[:2])  # segment from (0,0) to (1-delta, 1)
                target = pi / (1 - (1 - pi) * delta)
                self.assertTrue(got.a <= iv.mpf(target.numerator) / target.denominator <= got.b)

    def test_bedroc_normalisers_are_boltzmann_recalls_of_perfect_and_worst(self) -> None:
        for alpha in (Fraction(1, 10), Fraction(1), Fraction(20)):
            for pi in (Fraction(1, 20), Fraction(1, 2), Fraction(9, 10)):
                perfect = [
                    (Fraction(0), Fraction(0)),
                    (pi, Fraction(1)),
                    (Fraction(1), Fraction(1)),
                ]
                worst = [
                    (Fraction(0), Fraction(0)),
                    (1 - pi, Fraction(0)),
                    (Fraction(1), Fraction(1)),
                ]
                i_perf, i_min = bedroc_normalisers_closed_form_iv(alpha, pi)
                got_perf = boltzmann_recall_iv(alpha, perfect)
                got_min = boltzmann_recall_iv(alpha, worst)
                self.assertTrue(got_perf.a <= i_perf.b and i_perf.a <= got_perf.b)
                self.assertTrue(got_min.a <= i_min.b and i_min.a <= got_min.b)

    def test_bedroc_of_scores_below_ceiling_and_ceiling_matches_float_helper(self) -> None:
        rng = random.Random(6)
        for _ in range(60):
            k = rng.randint(2, 6)
            p, q = _rand_pair(rng, k)
            delta = discrete_tv(p, q)
            pi = Fraction(rng.randint(1, 9), 10)
            alpha = Fraction(rng.choice([1, 5, 20]))
            for scores in (_lr_scores(p, q), [Fraction(rng.randint(0, 3)) for _ in range(k)]):
                curve = fraction_recall_vertices(pi, roc_vertices(p, q, scores))
                val = bedroc_from_curve_iv(alpha, pi, curve)
                self.assertTrue(_le(val, bedroc_ceiling_iv(alpha, pi, delta)))
            self.assertAlmostEqual(
                float(bedroc_ceiling_iv(alpha, pi, delta).mid),
                bedroc_ceiling(float(alpha), float(pi), float(delta)),
                delta=1e-9,
            )

    def test_roc_ceiling_helper_and_validation(self) -> None:
        self.assertTrue(tv_ceiling_iv(Fraction(1, 2)).a <= 0.875 <= tv_ceiling_iv(Fraction(1, 2)).b)
        with self.assertRaises(ValueError):
            roc_vertices([Fraction(1, 2)], [Fraction(1)], [Fraction(0)])
        with self.assertRaises(ValueError):
            pr_auc_upper_iv(Fraction(1, 2), Fraction(0))
        with self.assertRaises(ValueError):
            boltzmann_recall_iv(Fraction(0), [(Fraction(0), Fraction(0))])


if __name__ == "__main__":
    unittest.main()
