"""Exact rational oracles for Sterbenz subtraction, round-to-odd, and quantization."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def sterbenz_diff_exact(m: int, n: int, grid_u: Fraction) -> tuple[Fraction, int]:
    """Check Sterbenz range n/2 <= m <= 2n and return exact (x - y, m - n)."""
    if grid_u <= 0 or n < 0:
        raise ValueError("grid_u > 0 and n >= 0 required")
    if 2 * m < n or m > 2 * n:
        raise ValueError("inputs outside Sterbenz factor-of-two interval")
    return Fraction(m - n, 1) * grid_u, m - n


def round_to_nearest_grid(x: Fraction, grid_u: Fraction) -> tuple[int, Fraction]:
    """Return nearest integer k = floor(x/u + 1/2) and exact rounding residual x - k*u."""
    if grid_u <= 0:
        raise ValueError("grid_u must be positive")
    k = math.floor(x / grid_u + Fraction(1, 2))
    return k, x - Fraction(k, 1) * grid_u


def argmax_margin_preserved(
    scores: Sequence[Fraction], quantized: Sequence[Fraction], delta: Fraction
) -> bool:
    """Verify unique top-1 argmax preservation under per-entry perturbation <= delta."""
    if len(scores) < 2 or len(scores) != len(quantized) or delta < 0:
        raise ValueError("require equal-length sequences of len >= 2 and delta >= 0")
    if any(abs(q - z) > delta for z, q in zip(scores, quantized)):
        raise ValueError("quantization error exceeds delta")
    best_idx = max(range(len(scores)), key=lambda i: scores[i])
    return all(quantized[i] < quantized[best_idx] for i in range(len(scores)) if i != best_idx)


def cancellation_condition_number(x: Fraction, y: Fraction) -> Fraction:
    """Return exact addition condition number (|x| + |y|) / |x + y|."""
    if x + y == 0:
        raise ValueError("x + y must be nonzero")
    return (abs(x) + abs(y)) / abs(x + y)
