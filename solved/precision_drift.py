"""Exact floating-point precision, hybrid trunk-denoiser drift, and sub-ULP barriers."""

from __future__ import annotations

from fractions import Fraction
from math import floor
from typing import Sequence


def higham_gamma_bound(k: int, u: Fraction) -> Fraction:
    """Return Higham's exact multiplicative rounding constant gamma_k = k*u / (1 - k*u)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    if u < 0:
        raise ValueError("u must be non-negative")
    ku = k * u
    if ku >= 1:
        raise ValueError("k * u must be strictly less than 1")
    return ku / (1 - ku)


def product_relative_error(deltas: Sequence[Fraction]) -> Fraction:
    """Exact relative error |prod_k (1 + delta_k) - 1|."""
    prod = Fraction(1)
    for d in deltas:
        prod *= 1 + d
    return abs(prod - 1)


def hybrid_trunk_diffusion_bound(
    eps_trunk: Fraction,
    lipschitz: Sequence[Fraction],
    u_denoiser: Fraction,
    step_magnitudes: Sequence[Fraction],
) -> Fraction:
    """Exact two-stage amplification bound eps_1 * prod L_j + u_2 * sum M_s prod_{j>s} L_j."""
    if len(lipschitz) != len(step_magnitudes):
        raise ValueError("lipschitz and step_magnitudes must have the same length")
    if eps_trunk < 0 or u_denoiser < 0:
        raise ValueError("eps_trunk and u_denoiser must be non-negative")
    for L, M in zip(lipschitz, step_magnitudes, strict=True):
        if L < 0 or M < 0:
            raise ValueError("lipschitz constants and step magnitudes must be non-negative")
    s_len = len(lipschitz)
    trunk_prod = Fraction(1)
    for L in lipschitz:
        trunk_prod *= L
    denoiser_sum = Fraction(0)
    for s in range(s_len):
        suffix = Fraction(1)
        for j in range(s + 1, s_len):
            suffix *= lipschitz[j]
        denoiser_sum += step_magnitudes[s] * suffix
    return eps_trunk * trunk_prod + u_denoiser * denoiser_sum


def contractive_error_envelope(
    e0: Fraction, rho: Fraction, eta: Fraction, steps: int
) -> tuple[Fraction, Fraction]:
    """Return exact (finite-step bound, asymptotic ceiling) for e_{k+1} <= rho * e_k + eta."""
    if steps < 0:
        raise ValueError("steps must be non-negative")
    if rho < 0 or rho >= 1:
        raise ValueError("rho must lie in [0, 1)")
    if eta < 0:
        raise ValueError("eta must be non-negative")
    rho_k = rho**steps
    finite_bound = rho_k * e0 + ((1 - rho_k) / (1 - rho)) * eta
    asymptotic = rho_k * e0 + eta / (1 - rho)
    return finite_bound, asymptotic


def nearest_grid_point(x: Fraction, spacing: Fraction) -> Fraction:
    """Round x to the nearest integer multiple of spacing (ties to upper)."""
    if spacing <= 0:
        raise ValueError("spacing must be positive")
    q = x / spacing
    k = floor(q + Fraction(1, 2))
    return k * spacing


def double_rounding_witness(delta_coarse: Fraction, delta_fine: Fraction) -> dict[str, Fraction]:
    """Construct an exact witness attaining |x_2 - x| = (Delta + delta) / 2 > Delta / 2."""
    if delta_coarse <= 0 or delta_fine <= 0:
        raise ValueError("grid spacings must be positive")
    x = delta_coarse / 2 - delta_fine / 2
    x1 = delta_coarse / 2
    x2 = delta_coarse
    return {
        "x": x,
        "x1": x1,
        "x2": x2,
        "stage1_err": abs(x1 - x),
        "stage2_err": abs(x2 - x1),
        "total_err": abs(x2 - x),
        "single_bound": delta_coarse / 2,
    }
