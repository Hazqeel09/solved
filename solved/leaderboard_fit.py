"""Exact rational and floating-point oracles for CV vs. leaderboard variance and probing limits."""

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


def public_private_shakeup_variance(
    sigma2: Fraction, n_pub: Fraction, n_priv: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (exact shake-up variance sigma2*(1/n_pub + 1/n_priv), equal-split floor 4*sigma2/N)."""
    if sigma2 <= 0 or n_pub <= 0 or n_priv <= 0:
        raise ValueError("require sigma2 > 0, n_pub > 0, n_priv > 0")
    v_diff = sigma2 * (Fraction(1) / n_pub + Fraction(1) / n_priv)
    floor = 4 * sigma2 / (n_pub + n_priv)
    return v_diff, floor


def adaptive_probe_bias_ceiling(sigma: float, n_holdout: float, num_submissions: float) -> float:
    """Sub-Gaussian max-of-M selection bias ceiling sigma * sqrt(2 ln M / n)."""
    if sigma <= 0.0 or n_holdout <= 0.0 or num_submissions < 1.0:
        raise ValueError("require sigma > 0, n_holdout > 0, num_submissions >= 1")
    return sigma * math.sqrt(2.0 * math.log(num_submissions) / n_holdout)


def oof_leakage_bias(rho: Fraction, l_true: Fraction, l_leak: Fraction) -> Fraction:
    """Exact optimistic OOF bias rho * (l_true - l_leak)."""
    if not (0 < rho <= 1) or not (l_leak < l_true):
        raise ValueError("require rho in (0, 1] and l_leak < l_true")
    return rho * (l_true - l_leak)


def ladder_max_updates(metric_bound: Fraction, step_eta: Fraction) -> int:
    """Maximum integer number of strictly improving Blum-Hardt Ladder updates floor(B / eta)."""
    if metric_bound < 0 or step_eta <= 0:
        raise ValueError("require metric_bound >= 0 and step_eta > 0")
    return math.floor(metric_bound / step_eta)
