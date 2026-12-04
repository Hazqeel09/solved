"""Exact rational and numerical oracles for 3-axis scaling, ridge DoF, and Mallows Cp."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def ridge_effective_df(singular_vals: Sequence[Fraction], lam: Fraction) -> Fraction:
    """Compute exact ridge effective degrees of freedom sum(s_i^2 / (s_i^2 + lam))."""
    if lam <= 0:
        raise ValueError("lam must be positive")
    return sum((s * s) / (s * s + lam) for s in singular_vals)


def mallows_cp(
    n_samples: Fraction, p_params: Fraction, sigma_sq: Fraction, bias_sq: Fraction
) -> Fraction:
    """Compute exact Mallows Cp expectation E[RSS]/sigma^2 - n + 2p = p + B^2/sigma^2."""
    if sigma_sq <= 0 or bias_sq < 0:
        raise ValueError("sigma_sq > 0 and bias_sq >= 0 required")
    erss = (n_samples - p_params) * sigma_sq + bias_sq
    return erss / sigma_sq - n_samples + Fraction(2, 1) * p_params


def chinchilla_symmetric_floor(
    coeff_a: float, coeff_b: float, compute_c: float, alpha: float
) -> float:
    """Return exact AM-GM floor 2 * sqrt(A * B) * (C / 6)^(-alpha / 2)."""
    if min(coeff_a, coeff_b, compute_c, alpha) <= 0.0:
        raise ValueError("all parameters must be positive")
    return 2.0 * math.sqrt(coeff_a * coeff_b) * ((compute_c / 6.0) ** (-alpha / 2.0))


def noise_overfit_delta(
    n_samples: Fraction, sigma_sq: Fraction, df1: Fraction, df2: Fraction
) -> Fraction:
    """Return exact excess noise risk sigma^2 * (df2 - df1) / N."""
    if n_samples <= 0 or sigma_sq <= 0 or df2 <= df1:
        raise ValueError("require n_samples > 0, sigma_sq > 0, and df2 > df1")
    return sigma_sq * (df2 - df1) / n_samples
