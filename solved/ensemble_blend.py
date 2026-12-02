"""Exact rational and floating-point oracles for ensemble blending diversity and variance bounds."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def krogh_vedelsby_decomp(
    weights: Sequence[Fraction], preds: Sequence[Fraction], target: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (ensemble sq error, weighted avg sq error, ensemble ambiguity)."""
    if len(weights) == 0 or len(weights) != len(preds):
        raise ValueError("weights and preds must be non-empty and share length")
    if any(w < 0 for w in weights) or sum(weights, Fraction(0)) != Fraction(1):
        raise ValueError("weights must be nonnegative and sum to 1")
    fbar = sum((w * f for w, f in zip(weights, preds, strict=True)), Fraction(0))
    ens_err = (fbar - target) ** 2
    avg_err = sum((w * (f - target) ** 2 for w, f in zip(weights, preds, strict=True)), Fraction(0))
    amb = sum((w * (f - fbar) ** 2 for w, f in zip(weights, preds, strict=True)), Fraction(0))
    return ens_err, avg_err, amb


def equicorrelated_ensemble_variance(
    num_models: int, sigma2: Fraction, rho: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (exact ensemble variance sigma2*(rho + (1-rho)/M), correlation floor rho*sigma2)."""
    if num_models < 1 or sigma2 <= 0 or not (0 <= rho <= 1):
        raise ValueError("require num_models >= 1, sigma2 > 0, rho in [0, 1]")
    var = sigma2 * (rho + (1 - rho) / Fraction(num_models))
    return var, rho * sigma2


def optimal_two_uncorr_blend(v1: Fraction, v2: Fraction) -> tuple[Fraction, Fraction]:
    """Return (optimal weight on model 2, minimum blend MSE v1*v2/(v1+v2))."""
    if v1 <= 0 or v2 <= 0:
        raise ValueError("variances must be positive")
    return v1 / (v1 + v2), v1 * v2 / (v1 + v2)


def prob_blend_log_gain(p1: float, p2: float) -> float:
    """Strict log-loss improvement -(ln p1 + ln p2)/2 - (-ln((p1+p2)/2)) >= 0."""
    if p1 <= 0.0 or p2 <= 0.0:
        raise ValueError("probabilities must be positive")
    return math.log(0.5 * (p1 + p2)) - 0.5 * (math.log(p1) + math.log(p2))


def extrapolative_variance_factor(alpha: Fraction) -> Fraction:
    """Exact noise amplification factor (1 + alpha)^2 + (-alpha)^2 = 1 + 2*alpha + 2*alpha^2."""
    if alpha <= 0:
        raise ValueError("alpha must be positive")
    return 1 + 2 * alpha + 2 * alpha * alpha
