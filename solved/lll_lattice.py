"""Exact rational and numerical oracles for LLL lattice reduction barriers."""

from __future__ import annotations

import math
from fractions import Fraction


def lovasz_lower_factor(delta: Fraction) -> Fraction:
    """Return exact Lovasz adjacent Gram-Schmidt contraction factor (delta - 1/4)."""
    if delta <= Fraction(1, 4) or delta > Fraction(1, 1):
        raise ValueError("delta must lie in (1/4, 1]")
    return delta - Fraction(1, 4)


def lll_svp_approx_sq(delta: Fraction, dim_n: int) -> Fraction:
    """Return exact squared LLL SVP approximation factor (1 / (delta - 1/4))^(n - 1)."""
    if dim_n < 1:
        raise ValueError("dim_n must be >= 1")
    alpha = lovasz_lower_factor(delta)
    return (Fraction(1, 1) / alpha) ** (dim_n - 1)


def gauss_2d_hermite_bound(n1_sq: float, n2_sq: float) -> tuple[float, float]:
    """Return (n1_sq, (2 / sqrt(3)) * sqrt(n1_sq * n2_sq)) for 2D Gauss-reduced basis."""
    if n1_sq < 0.0 or n2_sq < 0.0:
        raise ValueError("squared norms must be nonnegative")
    return n1_sq, (2.0 / math.sqrt(3.0)) * math.sqrt(n1_sq * n2_sq)


def lovasz_swap_ratio(n1_sq: Fraction, n2_proj_sq: Fraction) -> Fraction:
    """Return exact potential contraction ratio n2_proj_sq / n1_sq upon Lovasz swap."""
    if n1_sq <= 0 or n2_proj_sq < 0:
        raise ValueError("n1_sq > 0 and n2_proj_sq >= 0 required")
    return n2_proj_sq / n1_sq
