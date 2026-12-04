"""Exact rational oracles for empirical-Bayes shrinkage, James-Stein, and target encoding."""

from __future__ import annotations

from fractions import Fraction


def empirical_bayes_shrinkage(sig2: Fraction, prior_diff: Fraction) -> tuple[Fraction, Fraction]:
    """Return (alpha_star, optimal_mse) for scalar empirical-Bayes shrinkage."""
    if sig2 <= 0:
        raise ValueError("sig2 must be positive")
    d2 = prior_diff * prior_diff
    a_star = sig2 / (sig2 + d2)
    opt_mse = sig2 * d2 / (sig2 + d2)
    return a_star, opt_mse


def james_stein_risk(dim_d: int, sig2: Fraction, inv_norm_expect: Fraction) -> Fraction:
    """Return exact Stein risk d * sig2 - (d - 2)^2 * sig2^2 * c."""
    if dim_d < 1 or sig2 <= 0 or inv_norm_expect <= 0:
        raise ValueError("require dim_d >= 1, sig2 > 0, inv_norm_expect > 0")
    d = Fraction(dim_d, 1)
    return d * sig2 - (d - 2) * (d - 2) * sig2 * sig2 * inv_norm_expect


def target_encoding_mse(
    n_count: Fraction, sig2: Fraction, tau2: Fraction, smooth_m: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (mse_at_m, optimal_m_star, optimal_mse) for smoothed target encoding."""
    if min(n_count, sig2, tau2, smooth_m) <= 0:
        raise ValueError("all parameters must be positive")
    w = n_count / (n_count + smooth_m)
    mse = w * w * (sig2 / n_count) + (Fraction(1, 1) - w) ** 2 * tau2
    m_star = sig2 / tau2
    opt_mse = (sig2 * tau2) / (n_count * tau2 + sig2)
    return mse, m_star, opt_mse


def pooled_posterior_variance(
    prior_var: Fraction, obs_var: Fraction, n_count: Fraction
) -> Fraction:
    """Return exact precision-weighted posterior variance 1 / (1 / vp + n / sig2)."""
    if min(prior_var, obs_var, n_count) <= 0:
        raise ValueError("all parameters must be positive")
    return Fraction(1, 1) / (Fraction(1, 1) / prior_var + n_count / obs_var)
