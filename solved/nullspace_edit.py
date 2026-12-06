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


def _solve_exact(a: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact Gauss-Jordan solve of a square nonsingular system."""
    n = len(a)
    m = [list(row) + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            raise ValueError("singular system")
        m[c], m[piv] = m[piv], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c], strict=True)]
    return [m[i][n] for i in range(n)]


def project_out_span(
    key: Sequence[Fraction], preserved: Sequence[Sequence[Fraction]]
) -> list[Fraction]:
    """Component of `key` orthogonal to span(preserved), via the exact Gram system.

    The preserved keys must be linearly independent (nonsingular Gram matrix).
    """
    if not key or any(len(p) != len(key) for p in preserved):
        raise ValueError("preserved keys must have the dimension of key")
    if not preserved:
        return list(key)
    gram = [[dot(p, q) for q in preserved] for p in preserved]
    coeffs = _solve_exact(gram, [dot(p, key) for p in preserved])
    return [
        ki - sum(c * p[i] for c, p in zip(coeffs, preserved, strict=True))
        for i, ki in enumerate(key)
    ]


def constrained_min_norm_edit(
    w: Sequence[Fraction],
    key: Sequence[Fraction],
    preserved: Sequence[Sequence[Fraction]],
    target_v: Fraction,
) -> tuple[list[Fraction], Fraction]:
    """Minimum-norm edit w* of w with <w*, key> = target_v and <w*, p> = <w, p> for each preserved
    key p (independent). Returns (w*, ||w* - w||^2 = delta^2 / ||key_perp||^2).

    Raises ValueError if key lies in span(preserved) and target_v != <w, key> (infeasible).
    """
    if len(w) != len(key):
        raise ValueError("w and key must have equal dimension")
    k_perp = project_out_span(key, preserved)
    kp_sq = dot(k_perp, k_perp)
    delta = target_v - dot(w, key)
    if kp_sq == 0:
        if delta != 0:
            raise ValueError("key in span of preserved keys: target is infeasible")
        return list(w), Fraction(0)
    coeff = delta / kp_sq
    return [wi + coeff * q for wi, q in zip(w, k_perp, strict=True)], delta * delta / kp_sq
