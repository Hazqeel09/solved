"""Checks for results/certification-samples/PROOF.md."""

from __future__ import annotations

import math

import pytest

from solved.certification import (
    bernoulli_kl,
    bound_holds,
    detection_lower_bound,
    log_ratio,
    min_trials,
    zero_violation_power,
)

GRID = [(a, d) for a in (0.01, 0.02, 0.05, 0.1, 0.2) for d in (0.2, 0.1, 0.05, 0.01)]


def test_min_trials_is_the_tightest_integer() -> None:
    for alpha, delta in GRID:
        n = min_trials(alpha, delta)
        assert bound_holds(alpha, delta, n), (alpha, delta)
        assert not bound_holds(alpha, delta, n - 1), (alpha, delta)


def test_rule_of_three_reference_values() -> None:
    assert min_trials(0.05, 0.05) == 59
    assert min_trials(0.01, 0.05) == 299
    assert min_trials(0.05, 0.01) == 90


def test_min_trials_monotone_in_parameters() -> None:
    for alpha, delta in GRID:
        assert min_trials(alpha / 2, delta) >= min_trials(alpha, delta)
        assert min_trials(alpha, delta / 2) >= min_trials(alpha, delta)


def test_invalid_parameters_are_rejected() -> None:
    for bad in (0.0, 1.0, -0.1, 1.5):
        with pytest.raises(ValueError):
            min_trials(bad, 0.05)
        with pytest.raises(ValueError):
            min_trials(0.05, bad)


def test_log_ratio_exceeds_two() -> None:
    for alpha in (0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.49):
        assert log_ratio(alpha) > 2.0


def test_power_is_below_delta_squared() -> None:
    # Corollary 4: the minimal zero-violation test cannot detect a doubled rate.
    for alpha, delta in GRID:
        assert zero_violation_power(alpha, delta) < delta**2


def test_detection_bound_exceeds_bounding_requirement_in_the_rare_regime() -> None:
    # The gap is a small-rate phenomenon: at alpha = 0.2 the two bounds coincide, so the
    # claim is scoped to the regime where bounding is actually used (alpha <= 0.05).
    for alpha in (0.01, 0.02, 0.05):
        for delta in (0.2, 0.1, 0.05, 0.01):
            assert detection_lower_bound(alpha, delta) > min_trials(alpha, delta)


def test_bounds_coincide_when_the_rate_is_not_rare() -> None:
    # Documents the boundary of the previous claim rather than leaving it implicit.
    assert detection_lower_bound(0.2, 0.2) == min_trials(0.2, 0.2)


def test_kl_matches_hand_computation() -> None:
    assert bernoulli_kl(0.05, 0.10) == pytest.approx(0.016707, abs=1e-6)
    # KL is zero on the diagonal.
    for a in (0.01, 0.1, 0.4):
        assert bernoulli_kl(a, a) == pytest.approx(0.0, abs=1e-12)


def test_binomial_power_matches_formula() -> None:
    # Power at 2*alpha is exactly (1 - 2*alpha)^n.
    alpha, delta = 0.05, 0.05
    n = min_trials(alpha, delta)
    observed = sum(math.comb(n, 0) * (2 * alpha) ** 0 * (1 - 2 * alpha) ** n for _ in [0])
    assert observed == pytest.approx(zero_violation_power(alpha, delta), rel=1e-12)
