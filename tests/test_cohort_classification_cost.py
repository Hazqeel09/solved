"""Checks for results/cohort-classification-cost/PROOF.md."""

from __future__ import annotations

import math

import pytest

from solved.classification_cost import (
    bound_ratio,
    necessary_measurements,
    per_design_necessary,
    per_design_sufficient,
    sufficient_measurements,
)


def test_worked_values() -> None:
    sigma, gap, n, delta = 0.063, 0.026, 36, 0.05
    assert round(necessary_measurements(n, sigma, gap, delta)) == 841
    assert round(per_design_necessary(sigma, gap, delta / n)) == 23
    assert round(sufficient_measurements(n, sigma, gap, delta)) == 12297
    assert round(per_design_sufficient(n, sigma, gap, delta)) == 342


def test_necessary_is_below_sufficient() -> None:
    for n in (2, 5, 12, 36, 128):
        for gap in (0.01, 0.02, 0.05, 0.1):
            assert necessary_measurements(n, 0.063, gap, 0.05) <= sufficient_measurements(
                n, 0.063, gap, 0.05
            )


def test_cost_scales_linearly_in_cohort_size() -> None:
    one = necessary_measurements(10, 0.063, 0.026, 0.05)
    ten = necessary_measurements(100, 0.063, 0.026, 0.05)
    assert ten / one == pytest.approx(10.0, rel=0.15)


def test_quadratic_in_noise_over_gap() -> None:
    base = necessary_measurements(10, 0.063, 0.026, 0.05)
    doubled = necessary_measurements(10, 0.126, 0.026, 0.05)
    assert doubled / base == pytest.approx(4.0, rel=1e-9)


def test_ratio_matches_identity() -> None:
    n, d = 20, 0.05
    expected = 2.0 * math.log(2.0 * n / d) / (1.0 - 2.0 * d / n) ** 2
    assert bound_ratio(n, d) == pytest.approx(expected)


def test_invalid_parameters() -> None:
    with pytest.raises(ValueError):
        necessary_measurements(0, 0.063, 0.026, 0.05)
    with pytest.raises(ValueError):
        necessary_measurements(10, -1.0, 0.026, 0.05)
    with pytest.raises(ValueError):
        necessary_measurements(10, 0.063, 0.026, 0.0)
    with pytest.raises(ValueError):
        per_design_necessary(0.063, 0.026, 0.6)
