"""Exact rational and floating-point oracles for Hessian quantization and GPTQ compensation."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def gptq_two_var_compensation(
    h11: Fraction, h12: Fraction, h22: Fraction, delta1: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (optimal compensation delta2*, Schur minimum loss, uncompensated loss Q(0))."""
    if h22 <= 0 or h12 * h12 >= h11 * h22:
        raise ValueError("2x2 Hessian must be strictly positive definite")
    delta2_star = -(h12 / h22) * delta1
    q_min = Fraction(1, 2) * (h11 - (h12 * h12) / h22) * delta1 * delta1
    q_uncomp = Fraction(1, 2) * h11 * delta1 * delta1
    return delta2_star, q_min, q_uncomp


def am_gm_distortion_floor(distortions: Sequence[float]) -> tuple[float, float]:
    """Return (exact sum D_i, AM-GM lower floor d * (prod D_i)^(1/d))."""
    d = len(distortions)
    if d == 0 or any(x <= 0.0 for x in distortions):
        raise ValueError("distortions must be non-empty positive floats")
    total = sum(distortions)
    geom = math.exp(sum(math.log(x) for x in distortions) / d)
    return total, d * geom


def group_quant_mse_comparison(
    group_sizes: Sequence[Fraction], group_maxima: Sequence[Fraction], q_levels: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (group-wise worst-case MSE bound, global-scale worst-case MSE bound)."""
    if len(group_sizes) == 0 or len(group_sizes) != len(group_maxima) or q_levels <= 0:
        raise ValueError("require non-empty matching group sequences and q_levels > 0")
    if any(w < 0 for w in group_sizes) or any(m < 0 for m in group_maxima):
        raise ValueError("group sizes and maxima must be nonnegative")
    m_glob = max(group_maxima)
    denom = 4 * q_levels * q_levels
    group_mse = sum(
        (w * m * m / denom for w, m in zip(group_sizes, group_maxima, strict=True)), Fraction(0)
    )
    global_mse = sum(group_sizes, Fraction(0)) * m_glob * m_glob / denom
    return group_mse, global_mse
