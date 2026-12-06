"""Oracles for holdout statistics: blending, split variance, sub-Gaussian maxima, leakage, ladder."""

from __future__ import annotations

import math
from fractions import Fraction


def optimal_cv_pub_blend(
    sigma2: Fraction, n_cv: Fraction, n_pub: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (optimal CV weight w* = n_cv/(n_cv+n_pub), minimum variance sigma2/(n_cv+n_pub))."""
    if sigma2 <= 0 or n_cv <= 0 or n_pub <= 0:
        raise ValueError("require sigma2 > 0, n_cv > 0, n_pub > 0")
    w_star = n_cv / (n_cv + n_pub)
    v_star = sigma2 / (n_cv + n_pub)
    return w_star, v_star


def blend_variance(sigma2: Fraction, n_cv: Fraction, n_pub: Fraction, w: Fraction) -> Fraction:
    """Variance w^2 sigma2/n_cv + (1-w)^2 sigma2/n_pub of w*A + (1-w)*B for independent A, B."""
    if sigma2 <= 0 or n_cv <= 0 or n_pub <= 0:
        raise ValueError("require sigma2 > 0, n_cv > 0, n_pub > 0")
    return w * w * sigma2 / n_cv + (1 - w) ** 2 * sigma2 / n_pub


def public_private_shakeup_variance(
    sigma2: Fraction, n_pub: Fraction, n_priv: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (shake-up variance sigma2*(1/n_pub + 1/n_priv), harmonic floor 4*sigma2/(n_pub+n_priv))."""
    if sigma2 <= 0 or n_pub <= 0 or n_priv <= 0:
        raise ValueError("require sigma2 > 0, n_pub > 0, n_priv > 0")
    v_diff = sigma2 * (Fraction(1) / n_pub + Fraction(1) / n_priv)
    floor = 4 * sigma2 / (n_pub + n_priv)
    return v_diff, floor


def subgaussian_max_ceiling(sigma: float, n_holdout: float, num_submissions: float) -> float:
    """Bound sigma * sqrt(2 ln M / n) on E max_j X_j for M sub-Gaussian X_j, variance proxy sigma^2/n."""
    if sigma <= 0.0 or n_holdout <= 0.0 or num_submissions < 1.0:
        raise ValueError("require sigma > 0, n_holdout > 0, num_submissions >= 1")
    return sigma * math.sqrt(2.0 * math.log(num_submissions) / n_holdout)


def rademacher_max_expectation(scale: Fraction, m: int) -> Fraction:
    """Exact E max of m i.i.d. variables equal to +scale or -scale with probability 1/2 each.

    The maximum is -scale only when all m draws are -scale (probability 2^-m), so the expectation is
    scale * (1 - 2^(1-m)). Each variable is sub-Gaussian with variance proxy scale^2.
    """
    if scale < 0 or m < 1:
        raise ValueError("require scale >= 0 and m >= 1")
    return scale * (1 - Fraction(2) ** (1 - m))


def oof_leakage_bias(rho: Fraction, l_true: Fraction, l_leak: Fraction) -> Fraction:
    """Optimistic OOF bias rho * (l_true - l_leak) in the two-population mixture model."""
    if not (0 < rho <= 1) or not (l_leak < l_true):
        raise ValueError("require rho in (0, 1] and l_leak < l_true")
    return rho * (l_true - l_leak)


def ladder_max_updates(metric_bound: Fraction, step_eta: Fraction) -> int:
    """Maximum number floor(B / eta) of updates that each lower the score by >= eta within [0, B]."""
    if metric_bound < 0 or step_eta <= 0:
        raise ValueError("require metric_bound >= 0 and step_eta > 0")
    return math.floor(metric_bound / step_eta)
