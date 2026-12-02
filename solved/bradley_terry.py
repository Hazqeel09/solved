"""Exact arithmetic and floating-point oracles for Bradley-Terry / Elo rating barriers."""

from __future__ import annotations

import math
from fractions import Fraction


def bt_win_prob(r1: float, r2: float) -> float:
    """Logistic Bradley-Terry win probability 1 / (1 + exp(-(r1 - r2)))."""
    return 1.0 / (1.0 + math.exp(-(r1 - r2)))


def bt_nll_and_derivatives(diff: float) -> tuple[float, float, float]:
    """Return (ell(d) = ln(1 + exp(-d)), ell'(d) = -(1 - p), ell''(d) = p(1 - p))."""
    p = bt_win_prob(diff, 0.0)
    nll = math.log1p(math.exp(-diff)) if diff >= 0.0 else -diff + math.log1p(math.exp(diff))
    return nll, -(1.0 - p), p * (1.0 - p)


def elo_min_samples_floor(delta_rating: float, delta_prob: float) -> float:
    """Quadratic sample-complexity lower floor 8 ln(1 / (2 delta_prob)) / delta_rating^2."""
    if delta_rating <= 0.0 or not (0.0 < delta_prob < 0.5):
        raise ValueError("require delta_rating > 0 and 0 < delta_prob < 0.5")
    return 8.0 * math.log(1.0 / (2.0 * delta_prob)) / (delta_rating * delta_rating)


def elo_step_stats(
    k_factor: Fraction, p_pred: Fraction, p_true: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (expected rating drift K(p_true - p_pred), one-step variance K^2 p_true(1 - p_true))."""
    if k_factor <= 0 or not (0 < p_pred < 1) or not (0 <= p_true <= 1):
        raise ValueError("require K > 0, p_pred in (0, 1), p_true in [0, 1]")
    drift = k_factor * (p_true - p_pred)
    var = (k_factor**2) * p_true * (1 - p_true)
    return drift, var
