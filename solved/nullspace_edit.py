"""Exact null-space constrained weight editing, minimum-norm rank-1 edits, and capacity walls."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    """Exact rational inner product."""
    if len(a) != len(b):
        raise ValueError("vectors must have equal dimension")
    return sum(x * y for x, y in zip(a, b, strict=True))


def min_norm_rank1_edit(
    w: Sequence[Fraction], key: Sequence[Fraction], target_v: Fraction
) -> list[Fraction]:
    """Unique minimum-norm edit w* = w + ((v - <w, k>) / ||k||^2) * k."""
    if not w or len(w) != len(key):
        raise ValueError("w and key must be non-empty of equal dimension")
    k_sq = dot(key, key)
    if k_sq <= 0:
        raise ValueError("key must be nonzero")
    coeff = (target_v - dot(w, key)) / k_sq
    return [wi + coeff * ki for wi, ki in zip(w, key, strict=True)]


def null_projected_rank1_edit(
    w: Sequence[Fraction],
    key: Sequence[Fraction],
    key_perp: Sequence[Fraction],
    target_v: Fraction,
) -> tuple[list[Fraction], Fraction]:
    """Null-space-projected rank-1 edit along key_perp and its exact squared norm."""
    if not w or len(w) != len(key) or len(w) != len(key_perp):
        raise ValueError("w, key, and key_perp must be non-empty of equal dimension")
    kp_sq = dot(key_perp, key_perp)
    if kp_sq <= 0:
        raise ValueError("key_perp must be nonzero")
    k_par = [ki - kpi for ki, kpi in zip(key, key_perp, strict=True)]
    if dot(k_par, key_perp) != 0:
        raise ValueError("key_perp must be orthogonal to key - key_perp")
    delta = target_v - dot(w, key)
    coeff = delta / kp_sq
    w_star = [wi + coeff * kpi for wi, kpi in zip(w, key_perp, strict=True)]
    return w_star, (delta * delta) / kp_sq


def sequential_edit_interference(
    u1: Sequence[Fraction],
    u2: Sequence[Fraction],
    k1: Sequence[Fraction],
    alpha1: Fraction,
    alpha2: Fraction,
) -> tuple[Fraction, Fraction]:
    """Return exact (key1_drift, total_sq_norm) for sequential edits alpha1*u1 + alpha2*u2."""
    if len(u1) != len(u2) or len(u1) != len(k1) or not u1:
        raise ValueError("u1, u2, and k1 must be non-empty of equal dimension")
    drift = alpha2 * dot(u2, k1)
    total_sq = (
        alpha1 * alpha1 * dot(u1, u1)
        + alpha2 * alpha2 * dot(u2, u2)
        + 2 * alpha1 * alpha2 * dot(u1, u2)
    )
    return drift, total_sq
