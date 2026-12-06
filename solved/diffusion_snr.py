"""Exact arithmetic and floating-point oracles for diffusion log-SNR schedules and the Gaussian rate derivative."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def vp_snr(alpha: Fraction) -> Fraction:
    """Exact variance-preserving signal-to-noise ratio alpha / (1 - alpha)."""
    if not (0 < alpha < 1):
        raise ValueError("alpha must lie strictly in (0, 1)")
    return alpha / (1 - alpha)


def vp_log_snr(alpha: float) -> float:
    """Log-SNR ln(alpha / (1 - alpha)) for alpha in (0, 1)."""
    if not (0.0 < alpha < 1.0):
        raise ValueError("alpha must lie strictly in (0, 1)")
    return math.log(alpha / (1.0 - alpha))


def logistic_alpha(log_snr: float) -> float:
    """Exact inverse schedule alpha = 1 / (1 + exp(-log_snr))."""
    return 1.0 / (1.0 + math.exp(-log_snr))


def tweedie_mixture_score(
    weights: Sequence[float], means: Sequence[float], sigma: float, x: float
) -> tuple[float, float, float]:
    """Return (density p(x), posterior mean E[mu|x], Tweedie score (E[mu|x]-x)/sigma^2)."""
    if len(weights) == 0 or len(weights) != len(means):
        raise ValueError("weights and means must be non-empty and have equal length")
    if sigma <= 0.0:
        raise ValueError("sigma must be positive")
    if any(w <= 0.0 for w in weights):
        raise ValueError("all mixture weights must be positive")
    var = sigma * sigma
    terms = [
        w * math.exp(-((x - m) ** 2) / (2.0 * var)) for w, m in zip(weights, means, strict=True)
    ]
    density = sum(terms)
    post_mean = sum(t * m for t, m in zip(terms, means, strict=True)) / density
    score = (post_mean - x) / var
    return density, post_mean, score


def gaussian_wiener_mmse(variance: Fraction, snr: Fraction) -> Fraction:
    """Exact linear Gaussian Wiener MMSE v / (1 + v * snr)."""
    if variance <= 0 or snr < 0:
        raise ValueError("variance must be positive and snr nonnegative")
    return variance / (1 + variance * snr)


def gaussian_capacity_nats(variance: float, snr: float) -> float:
    """Exact Gaussian mutual information (1/2) ln(1 + v * snr)."""
    if variance <= 0.0 or snr < 0.0:
        raise ValueError("variance must be positive and snr nonnegative")
    return 0.5 * math.log(1.0 + variance * snr)


def schedule_quadratic_error(deltas: Sequence[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Return (sum Delta_k^2, uniform lower floor Lambda^2/K, excess variance sum (Delta_k-bar)^2)."""
    k = len(deltas)
    if k == 0:
        raise ValueError("deltas must be non-empty")
    total = sum(deltas, Fraction(0))
    mean = total / k
    sq_sum = sum((d * d for d in deltas), Fraction(0))
    floor = total * total / k
    excess = sum(((d - mean) ** 2 for d in deltas), Fraction(0))
    return sq_sum, floor, excess


def linear_risk_by_enumeration(x0: Fraction, gain: Fraction, c: Fraction) -> Fraction:
    """Exact E (X - c Y)^2 for Y = gain*X + N, X = +-x0 and N = +-1 independent and equiprobable.

    Enumerates the four equiprobable outcomes: an independent oracle for the channel risk
    (1 - c*gain)^2 * v + c^2 with v = x0^2 (mean-zero noise of variance 1, E X^2 = v).
    """
    total = Fraction(0)
    for x in (x0, -x0):
        for n in (Fraction(1), Fraction(-1)):
            y = gain * x + n
            total += (x - c * y) ** 2
    return total / 4


def wiener_gain(v: Fraction, gain: Fraction) -> Fraction:
    """Optimal linear coefficient c* = g v / (1 + g^2 v) for Y = g X + N, Var N = 1."""
    if v <= 0:
        raise ValueError("v must be positive")
    return gain * v / (1 + gain * gain * v)
