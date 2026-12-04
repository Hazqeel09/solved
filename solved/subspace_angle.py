"""Exact rational oracles for subspace principal angles and two-donor edit geometry."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def rank1_projector_frob_sq(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """Compute exact ||u u^T - v v^T||_F^2 = 2 * (1 - <u, v>^2) for unit vectors u, v."""
    if not u or len(u) != len(v):
        raise ValueError("u and v must be nonempty and equal length")
    if sum(x * x for x in u) != 1 or sum(y * y for y in v) != 1:
        raise ValueError("u and v must be unit vectors")
    dot = sum(x * y for x, y in zip(u, v))
    return Fraction(2, 1) * (Fraction(1, 1) - dot * dot)


def two_donor_min_norm_sq(a: Fraction, b: Fraction, cosine_c: Fraction) -> Fraction:
    """Return exact minimum squared edit norm (a^2 + b^2 - 2 a b c) / (1 - c^2)."""
    if cosine_c * cosine_c >= 1:
        raise ValueError("cosine_c must satisfy c^2 < 1")
    return (a * a + b * b - Fraction(2, 1) * a * b * cosine_c) / (
        Fraction(1, 1) - cosine_c * cosine_c
    )


def gram_schmidt_residual(
    u: Sequence[Fraction], v: Sequence[Fraction]
) -> tuple[list[Fraction], Fraction]:
    """Return (v_perp, ||v_perp||^2) orthogonalizing v against unit vector u."""
    if not u or len(u) != len(v):
        raise ValueError("u and v must be nonempty and equal length")
    if sum(x * x for x in u) != 1:
        raise ValueError("u must be a unit vector")
    proj = sum(x * y for x, y in zip(u, v))
    perp = [y - proj * x for x, y in zip(u, v)]
    return perp, sum(z * z for z in perp)
