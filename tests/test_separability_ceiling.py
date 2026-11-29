"""Exact, adversarial, and quadrature checks for results/separability-ceiling/PROOF.md."""

from __future__ import annotations

import math
import random
from fractions import Fraction

import pytest

from solved.separability import (
    bedroc_ceiling,
    construction_auc,
    discrete_auc,
    discrete_tv,
    enrichment_factor_ceiling,
    enrichment_factor_ceiling_exact,
    naive_ceiling,
    pr_auc_lower,
    pr_auc_lower_exact,
    pr_auc_upper,
    tv_auc_ceiling,
    tv_auc_ceiling_exact,
    tv_auc_lower,
)


def test_roc_auc_endpoints_and_monotonicity() -> None:
    assert tv_auc_ceiling_exact(Fraction(0)) == Fraction(1, 2)
    assert tv_auc_ceiling_exact(Fraction(1)) == Fraction(1)
    assert tv_auc_lower(0.0) == pytest.approx(0.5)
    assert tv_auc_lower(1.0) == pytest.approx(1.0)
    values = [tv_auc_ceiling_exact(Fraction(d, 20)) for d in range(21)]
    assert all(b >= a for a, b in zip(values[:-1], values[1:], strict=True))


def test_three_point_construction_exact_attainment_and_naive_refutation() -> None:
    for num in range(21):
        d = Fraction(num, 20)
        p = [Fraction(0), Fraction(1) - d, d]
        q = [d, Fraction(1) - d, Fraction(0)]
        s = [Fraction(0), Fraction(1), Fraction(2)]
        assert discrete_tv(p, q) == d
        assert discrete_auc(p, q, s) == tv_auc_ceiling_exact(d)
        assert construction_auc(float(d)) == pytest.approx(tv_auc_ceiling(float(d)), abs=1e-12)
    # Naive bound (1 + d)/2 is the lower bound on optimal AUC, not an upper bound.
    assert tv_auc_ceiling_exact(Fraction(1, 2)) == Fraction(7, 8)
    assert naive_ceiling(0.5) == pytest.approx(0.75)
    assert construction_auc(0.5) > naive_ceiling(0.5)


def test_discrete_roc_auc_ceiling_on_random_exact_distributions() -> None:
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
        assert discrete_auc(p, q, scores_rand) <= ceil
        # Likelihood-ratio ordering (put q_i == 0 at top)
        lr_scores = [Fraction(10**9) if qy == 0 else px / qy for px, qy in zip(p, q, strict=True)]
        auc_opt = discrete_auc(p, q, lr_scores)
        assert Fraction(1, 2) + delta / 2 <= auc_opt <= ceil


def test_pr_auc_envelope_bounds_and_convex_curve_quadrature() -> None:
    # Endpoints
    for pi in (0.01, 0.05, 0.2, 0.5, 0.9):
        assert pr_auc_lower(pi, 0.0) == pytest.approx(pi)
        assert pr_auc_upper(pi, 0.0) == pytest.approx(pi)
        assert pr_auc_lower(pi, 1.0) == pytest.approx(1.0)
        assert pr_auc_upper(pi, 1.0) == pytest.approx(1.0)
        assert pr_auc_lower_exact(Fraction(1, 20), Fraction(1, 5)) == Fraction(5, 81)

    # Check two-segment convex ROC curves across all corners r0 in [delta, 1]
    n_grid = 2000
    for pi in (0.02, 0.05, 0.25, 0.6):
        for delta in (0.05, 0.2, 0.5, 0.85):
            lo = pr_auc_lower(pi, delta)
            hi = pr_auc_upper(pi, delta)
            assert pi < lo < hi < 1.0
            for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
                r0 = delta + frac * (1.0 - delta)
                # Midpoint Riemann sum on (0, 1)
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
                assert secant_acc / n_grid <= 1.0 - delta + 1e-3
                assert lo - 1e-3 <= pr_val <= hi + 1e-3


def test_enrichment_factor_ceiling_exact_and_attainable() -> None:
    for pi_n in (1, 5, 20, 50):
        pi = Fraction(pi_n, 100)
        for d_n in (0, 10, 20, 50, 100):
            delta = Fraction(d_n, 100)
            for chi_n in (1, 5, 10, 50, 100):
                chi = Fraction(chi_n, 100)
                ef_max = enrichment_factor_ceiling_exact(pi, delta, chi)
                r = min(Fraction(1), chi / pi, chi + (Fraction(1) - pi) * delta)
                t = (chi - pi * r) / (Fraction(1) - pi)
                assert Fraction(0) <= t <= Fraction(1)
                assert Fraction(0) <= r <= Fraction(1)
                assert r - t <= delta
                assert pi * r + (Fraction(1) - pi) * t == chi
                assert r / chi == ef_max
                assert enrichment_factor_ceiling(
                    float(pi), float(delta), float(chi)
                ) == pytest.approx(float(ef_max), rel=1e-12)


def test_bedroc_ceiling_properties_and_small_alpha_limit() -> None:
    for pi in (0.05, 0.2, 0.5, 0.8):
        for delta in (0.0, 0.1, 0.2, 0.5, 0.8, 1.0):
            assert bedroc_ceiling(1e-5, pi, delta) == pytest.approx(tv_auc_ceiling(delta), abs=1e-4)
            b20 = bedroc_ceiling(20.0, pi, delta)
            assert 0.0 <= b20 <= 1.0 + 1e-12
        assert bedroc_ceiling(20.0, pi, 1.0) == pytest.approx(1.0, abs=1e-12)
        # Worked table spot checks at pi = 0.05
    assert bedroc_ceiling(20.0, 0.05, 0.10) == pytest.approx(0.2221, abs=1e-4)
    assert bedroc_ceiling(20.0, 0.05, 0.20) == pytest.approx(0.3515, abs=1e-4)
    assert bedroc_ceiling(20.0, 0.05, 0.50) == pytest.approx(0.6704, abs=1e-4)


def test_worked_table_values() -> None:
    assert pr_auc_lower(0.05, 0.10) == pytest.approx(0.0552, abs=1e-4)
    assert pr_auc_upper(0.05, 0.10) == pytest.approx(0.1697, abs=1e-4)
    assert pr_auc_lower(0.05, 0.20) == pytest.approx(0.0617, abs=1e-4)
    assert pr_auc_upper(0.05, 0.20) == pytest.approx(0.2817, abs=1e-4)
    assert enrichment_factor_ceiling(0.05, 0.10, 0.05) == pytest.approx(2.90, abs=1e-12)
    assert enrichment_factor_ceiling(0.05, 0.20, 0.05) == pytest.approx(4.80, abs=1e-12)
    assert enrichment_factor_ceiling(0.05, 0.50, 0.05) == pytest.approx(10.50, abs=1e-12)
    assert enrichment_factor_ceiling(0.20, 0.20, 0.05) == pytest.approx(4.20, abs=1e-12)


def test_invalid_inputs_rejected() -> None:
    for bad in (-0.01, 1.01):
        with pytest.raises(ValueError):
            tv_auc_ceiling(bad)
        with pytest.raises(ValueError):
            pr_auc_upper(0.5, bad)
    for bad_pi in (0.0, 1.0, -0.1, 1.2):
        with pytest.raises(ValueError):
            pr_auc_lower(bad_pi, 0.2)
        with pytest.raises(ValueError):
            enrichment_factor_ceiling(bad_pi, 0.2, 0.1)
    with pytest.raises(ValueError):
        bedroc_ceiling(0.0, 0.1, 0.2)
    with pytest.raises(ValueError):
        enrichment_factor_ceiling(0.1, 0.2, 0.0)
    assert math.isfinite(bedroc_ceiling(5.0, 0.1, 0.3))
