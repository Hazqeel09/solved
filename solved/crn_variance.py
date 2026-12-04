"""Exact rational oracles for CRN paired seeds, antithetic variates, and stratification."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def crn_difference_variance(
    sigma_x: Fraction, sigma_y: Fraction, rho: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (v_independent, v_crn) for paired difference estimator."""
    if sigma_x <= 0 or sigma_y <= 0 or rho < -1 or rho > 1:
        raise ValueError("require sigma > 0 and rho in [-1, 1]")
    v_ind = sigma_x * sigma_x + sigma_y * sigma_y
    v_crn = v_ind - Fraction(2, 1) * rho * sigma_x * sigma_y
    return v_ind, v_crn


def antithetic_mean_variance(sigma: Fraction, rho: Fraction) -> Fraction:
    """Return exact variance (1 + rho) * sigma^2 / 2 of antithetic average."""
    if sigma <= 0 or rho < -1 or rho > 1:
        raise ValueError("require sigma > 0 and rho in [-1, 1]")
    return (Fraction(1, 1) + rho) * sigma * sigma / Fraction(2, 1)


def seat_swapped_diff(mu_a: Fraction, mu_b: Fraction, seat_bias: Fraction) -> Fraction:
    """Return exact seat-swapped paired difference cancelling seat_bias."""
    d1 = (mu_a + seat_bias) - (mu_b - seat_bias)
    d2 = (mu_a - seat_bias) - (mu_b + seat_bias)
    return (d1 + d2) / Fraction(2, 1)


def stratified_variance_decomp(
    weights: Sequence[Fraction], means: Sequence[Fraction], within_vars: Sequence[Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (within_var, between_var, total_var) under Law of Total Variance."""
    if not weights or not (len(weights) == len(means) == len(within_vars)):
        raise ValueError("nonempty equal-length sequences required")
    if any(w < 0 for w in weights) or sum(weights, Fraction(0, 1)) != 1:
        raise ValueError("weights must be nonnegative and sum to 1")
    grand_mean = sum(w * m for w, m in zip(weights, means))
    within = sum(w * v for w, v in zip(weights, within_vars))
    between = sum(w * (m - grand_mean) ** 2 for w, m in zip(weights, means))
    return within, between, within + between
