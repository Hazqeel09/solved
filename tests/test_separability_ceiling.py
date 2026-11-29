"""Checks for results/separability-ceiling/PROOF.md."""

from __future__ import annotations

import random

import pytest

from solved.separability import (
    construction_auc,
    naive_ceiling,
    tv_auc_ceiling,
)


def test_endpoints() -> None:
    assert tv_auc_ceiling(0.0) == pytest.approx(0.5)
    assert tv_auc_ceiling(1.0) == pytest.approx(1.0)


def test_monotone_increasing() -> None:
    values = [tv_auc_ceiling(d / 20) for d in range(21)]
    assert all(b >= a for a, b in zip(values, values[1:]))


def test_construction_attains_the_ceiling() -> None:
    for d in [i / 20 for i in range(21)]:
        assert construction_auc(d) == pytest.approx(tv_auc_ceiling(d), abs=1e-12)


def test_naive_form_is_false_at_one_half() -> None:
    # The construction exceeds the naive bound, so (1 + delta)/2 cannot be a ceiling.
    assert construction_auc(0.5) == pytest.approx(0.875)
    assert naive_ceiling(0.5) == pytest.approx(0.75)
    assert construction_auc(0.5) > naive_ceiling(0.5)


def test_naive_form_never_exceeds_the_sharp_bound() -> None:
    # The naive value is a *weaker* statement only where it is below the sharp one.
    assert all(naive_ceiling(d / 10) <= tv_auc_ceiling(d / 10) + 1e-12 for d in range(11))


def test_sampling_matches_the_closed_form() -> None:
    rng = random.Random(11)
    d = 0.4
    # Distinguish events with a shared point at score 1.0, separated points at 2.0 and 0.0.
    n = 40000
    wins = ties = 0
    for _ in range(n):
        x = 2.0 if rng.random() < d else 1.0
        y = 0.0 if rng.random() < d else 1.0
        if x > y:
            wins += 1
        elif x == y:
            ties += 1
    empirical = (wins + 0.5 * ties) / n
    assert empirical == pytest.approx(tv_auc_ceiling(d), abs=0.01)


def test_invalid_delta_rejected() -> None:
    for bad in (-0.01, 1.01):
        with pytest.raises(ValueError):
            tv_auc_ceiling(bad)
