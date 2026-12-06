"""Exact oracles for Hessian-weighted rounding bounds, two-variable compensation, bit allocation.

Model assumptions (as in the Lean module): diagonal Hessian rounding loss, high-resolution layer
distortion h_i * 4^(-b_i), real/integer bit allocations without sign constraints. The two-variable
compensation is the OBS/OBQ update for one pair of weights, not the full GPTQ algorithm.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction
from itertools import product


def diagonal_rounding_loss_and_bound(
    hess_diag: Sequence[Fraction], errors: Sequence[Fraction], steps: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Return ((1/2) sum h_i d_i^2, (1/8) sum h_i s_i^2) for |d_i| <= s_i / 2, h_i >= 0."""
    if not (len(hess_diag) == len(errors) == len(steps)) or len(hess_diag) == 0:
        raise ValueError("inputs must be non-empty and of equal length")
    if any(h < 0 for h in hess_diag) or any(s < 0 for s in steps):
        raise ValueError("Hessian diagonal and steps must be nonnegative")
    if any(2 * abs(e) > s for e, s in zip(errors, steps, strict=True)):
        raise ValueError("rounding errors must satisfy |error| <= step / 2")
    loss = Fraction(1, 2) * sum(
        (h * e * e for h, e in zip(hess_diag, errors, strict=True)), Fraction(0)
    )
    bound = Fraction(1, 8) * sum(
        (h * s * s for h, s in zip(hess_diag, steps, strict=True)), Fraction(0)
    )
    return loss, bound


def two_variable_loss(
    h11: Fraction, h12: Fraction, h22: Fraction, delta1: Fraction, delta2: Fraction
) -> Fraction:
    """Q(delta2) = (1/2)(h11 d1^2 + 2 h12 d1 d2 + h22 d2^2)."""
    return Fraction(1, 2) * (h11 * delta1**2 + 2 * h12 * delta1 * delta2 + h22 * delta2**2)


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


def bit_loss_integer(h: Sequence[Fraction], bits: Sequence[int]) -> Fraction:
    """sum h_i 4^(-b_i) for integer bits (negative allowed: the model has no sign constraint)."""
    if len(h) != len(bits) or len(h) == 0 or any(x <= 0 for x in h):
        raise ValueError("need equal-length non-empty inputs with h_i > 0")
    return sum((x * Fraction(4) ** (-b) for x, b in zip(h, bits, strict=True)), Fraction(0))


def bit_floor_power(h: Sequence[Fraction], total_bits: int) -> Fraction:
    """d^d * prod(h) * 4^(-B): the d-th power of the real lower bound d (prod h)^(1/d) 4^(-B/d)."""
    if len(h) == 0 or any(x <= 0 for x in h):
        raise ValueError("need non-empty h with h_i > 0")
    d = len(h)
    return Fraction(d) ** d * math.prod(h) * Fraction(4) ** (-total_bits)


def brute_force_integer_allocation(
    h: Sequence[Fraction], total_bits: int, lo: int, hi: int
) -> tuple[Fraction, tuple[int, ...]]:
    """Exhaustive minimum of bit_loss_integer over integer b_i in [lo, hi] with sum b_i = B."""
    if lo > hi or len(h) == 0 or len(h) > 5:
        raise ValueError("require lo <= hi and 1 <= len(h) <= 5")
    best: tuple[Fraction, tuple[int, ...]] | None = None
    for bits in product(range(lo, hi + 1), repeat=len(h)):
        if sum(bits) != total_bits:
            continue
        loss = bit_loss_integer(h, bits)
        if best is None or loss < best[0]:
            best = (loss, bits)
    if best is None:
        raise ValueError("no allocation with the requested total in the range")
    return best


def real_optimal_allocation(h: Sequence[float], total_bits: float) -> list[float]:
    """b*_i = B/d + log4(h_i / G), G the geometric mean (float; sanity use only)."""
    if len(h) == 0 or any(x <= 0 for x in h):
        raise ValueError("need non-empty positive h")
    d = len(h)
    log_g = sum(math.log(x) for x in h) / d
    return [total_bits / d + (math.log(x) - log_g) / math.log(4) for x in h]


def outlier_step_ratio(outlier_max: Fraction, sigma: Fraction) -> Fraction:
    """Ratio M / sigma of grid steps when the grid range is set by M instead of sigma."""
    if not (0 < sigma < outlier_max):
        raise ValueError("require 0 < sigma < outlier_max")
    return outlier_max / sigma


def group_quant_mse_comparison(
    group_sizes: Sequence[Fraction], group_maxima: Sequence[Fraction], q_levels: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (group-wise worst-case bound, global-scale worst-case bound), both sum w M^2 / (4 Q^2)
    with the global maximum for the second."""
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
