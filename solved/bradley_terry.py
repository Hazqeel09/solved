"""Oracles for Bradley-Terry / Elo: logistic model, Hoeffding sample size, Elo update moments."""

from __future__ import annotations

import math
from fractions import Fraction


def bt_win_prob(r1: float, r2: float) -> float:
    """Logistic Bradley-Terry win probability 1 / (1 + exp(-(r1 - r2)))."""
    d = r1 - r2
    if d >= 0.0:
        return 1.0 / (1.0 + math.exp(-d))
    e = math.exp(d)  # no overflow for very negative d
    return e / (1.0 + e)


def bt_nll_and_derivatives(diff: float) -> tuple[float, float, float]:
    """Return (ell(d) = ln(1 + exp(-d)), ell'(d) = -(1 - p), ell''(d) = p(1 - p))."""
    p = bt_win_prob(diff, 0.0)
    nll = math.log1p(math.exp(-diff)) if diff >= 0.0 else -diff + math.log1p(math.exp(diff))
    return nll, -(1.0 - p), p * (1.0 - p)


def majority_error_exact(mu: Fraction, n: int) -> Fraction:
    """Exact P(2 * wins <= n) for n independent Bernoulli(mu) games (binomial sum).

    This is the probability that the observed win count is at most n/2, i.e. the probability that
    a majority/threshold decision fails to favour the stronger player when mu >= 1/2.
    """
    if not (0 <= mu <= 1) or n < 0:
        raise ValueError("require 0 <= mu <= 1 and n >= 0")
    return sum(
        (math.comb(n, k) * mu**k * (1 - mu) ** (n - k) for k in range(n + 1) if 2 * k <= n),
        Fraction(0),
    )


def hoeffding_sufficient_samples(margin: float, delta: float) -> float:
    """Hoeffding sufficient number of games ln(1/delta) / (2 margin^2).

    If n >= this value and the win probability is 1/2 + margin (margin > 0), the probability that
    at most half the games are won is at most delta. It is a sufficient size, not a necessary one.
    """
    if margin <= 0.0 or not (0.0 < delta < 1.0):
        raise ValueError("require margin > 0 and 0 < delta < 1")
    return math.log(1.0 / delta) / (2.0 * margin * margin)


def elo_step_distribution(
    k_factor: Fraction, p_pred: Fraction, p_true: Fraction
) -> list[tuple[Fraction, Fraction]]:
    """Return the law of the one-game Elo increment K(y - p_pred) as (probability, value) pairs."""
    if k_factor <= 0 or not (0 < p_pred < 1) or not (0 <= p_true <= 1):
        raise ValueError("require K > 0, p_pred in (0, 1), p_true in [0, 1]")
    return [(p_true, k_factor * (1 - p_pred)), (1 - p_true, k_factor * (0 - p_pred))]


def elo_step_stats(
    k_factor: Fraction, p_pred: Fraction, p_true: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (expected rating drift K(p_true - p_pred), one-step variance K^2 p_true(1 - p_true))."""
    if k_factor <= 0 or not (0 < p_pred < 1) or not (0 <= p_true <= 1):
        raise ValueError("require K > 0, p_pred in (0, 1), p_true in [0, 1]")
    drift = k_factor * (p_true - p_pred)
    var = (k_factor**2) * p_true * (1 - p_true)
    return drift, var
