"""Exact generator-vs-selector regret, Best-of-K sample walls, and scorer noise bounds."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def regret_decomposition(
    weights: Sequence[Fraction],
    q_sel: Sequence[Fraction],
    q_max: Sequence[Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (total_shortfall, generator_ceiling_gap, selector_regret)."""
    if not weights or len(weights) != len(q_sel) or len(weights) != len(q_max):
        raise ValueError("weights, q_sel, and q_max must be non-empty of equal length")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must form a probability distribution")
    for s, m in zip(q_sel, q_max, strict=True):
        if s > m or m > 1:
            raise ValueError("must satisfy q_sel <= q_max <= 1")
    e_sel = sum(w * s for w, s in zip(weights, q_sel, strict=True))
    e_max = sum(w * m for w, m in zip(weights, q_max, strict=True))
    return 1 - e_sel, 1 - e_max, e_max - e_sel


def best_of_k_sample_sandwich(p: float, delta: float) -> tuple[float, float, float]:
    """Return (lower_bound, exact_K_star, upper_bound) for 1 - (1 - p)^K >= 1 - delta."""
    if not (0.0 < p < 1.0) or not (0.0 < delta < 1.0):
        raise ValueError("p and delta must lie strictly in (0, 1)")
    log_inv = math.log(1.0 / delta)
    k_star = log_inv / (-math.log(1.0 - p))
    lower = ((1.0 - p) / p) * log_inv
    upper = (1.0 / p) * log_inv
    return lower, k_star, upper


def best_of_k_expected_max(
    deltas: Sequence[Fraction], cdfs: Sequence[Fraction], k: int
) -> Fraction:
    """Exact layer-cake Best-of-K expectation sum_j delta_j * (1 - F_j^k)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    if len(deltas) != len(cdfs):
        raise ValueError("deltas and cdfs must have equal length")
    if any(d < 0 for d in deltas) or sum(deltas) > 1:
        raise ValueError("deltas must be nonnegative with sum <= 1")
    if any(f < 0 or f > 1 for f in cdfs):
        raise ValueError("cdfs must lie in [0, 1]")
    return sum(d * (1 - f**k) for d, f in zip(deltas, cdfs, strict=True))


def capture_fraction(mu_rand: Fraction, mu_sel: Fraction, mu_oracle: Fraction) -> Fraction:
    """Exact normalized capture fraction (mu_sel - mu_rand) / (mu_oracle - mu_rand)."""
    if not (mu_rand <= mu_sel <= mu_oracle) or mu_rand >= mu_oracle:
        raise ValueError("must satisfy mu_rand <= mu_sel <= mu_oracle and mu_rand < mu_oracle")
    return (mu_sel - mu_rand) / (mu_oracle - mu_rand)


def scorer_noise_regret(
    true_q: Sequence[Fraction], noisy_s: Sequence[Fraction]
) -> tuple[int, int, Fraction, Fraction]:
    """Return (k_opt, k_sel, regret, max_abs_scorer_error)."""
    if not true_q or len(true_q) != len(noisy_s):
        raise ValueError("true_q and noisy_s must be non-empty of equal length")
    k_opt = max(range(len(true_q)), key=lambda i: true_q[i])
    k_sel = max(range(len(noisy_s)), key=lambda i: noisy_s[i])
    regret = true_q[k_opt] - true_q[k_sel]
    max_err = max(abs(s - q) for q, s in zip(true_q, noisy_s, strict=True))
    return k_opt, k_sel, regret, max_err
