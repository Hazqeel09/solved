"""Exact rational and floating-point oracles for ensemble blending diversity and variance bounds."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from .mpmath_scope import iv_workdps


def krogh_vedelsby_decomp(
    weights: Sequence[Fraction], preds: Sequence[Fraction], target: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (ensemble sq error, weighted avg sq error, ensemble ambiguity).

    The identity ens = avg - amb holds for any real weights summing to 1; only the inequality
    ens <= avg (amb >= 0) needs nonnegative weights.
    """
    if len(weights) == 0 or len(weights) != len(preds):
        raise ValueError("weights and preds must be non-empty and share length")
    if sum(weights, Fraction(0)) != Fraction(1):
        raise ValueError("weights must sum to 1")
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


def covariance_blend_variance(
    weights: Sequence[Fraction], cov: Sequence[Sequence[Fraction]]
) -> Fraction:
    """Variance w' C w of a blend with weights w of predictors with covariance matrix C."""
    n = len(weights)
    if n == 0 or len(cov) != n or any(len(r) != n for r in cov):
        raise ValueError("weights and covariance must be non-empty and conformable")
    return sum(
        (weights[i] * cov[i][j] * weights[j] for i in range(n) for j in range(n)), Fraction(0)
    )


def equicorrelated_covariance(
    num_models: int, sigma2: Fraction, rho: Fraction
) -> list[list[Fraction]]:
    """Covariance matrix with sigma2 on the diagonal and rho*sigma2 off it."""
    if num_models < 1 or sigma2 <= 0 or not (0 <= rho <= 1):
        raise ValueError("require num_models >= 1, sigma2 > 0, rho in [0, 1]")
    return [
        [sigma2 if i == j else rho * sigma2 for j in range(num_models)] for i in range(num_models)
    ]


@iv_workdps(30)
def certified_prob_blend_gain_positive(p1: Fraction, p2: Fraction) -> bool:
    """True iff interval arithmetic proves ln((p1+p2)/2) - (ln p1 + ln p2)/2 > 0 (needs p1 != p2)."""
    from mpmath import iv

    if p1 <= 0 or p2 <= 0:
        raise ValueError("probabilities must be positive")
    a = iv.mpf(p1.numerator) / iv.mpf(p1.denominator)
    b = iv.mpf(p2.numerator) / iv.mpf(p2.denominator)
    gain = iv.log((a + b) / 2) - (iv.log(a) + iv.log(b)) / 2
    return bool(gain.a > 0)
