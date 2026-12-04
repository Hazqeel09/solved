"""Exact rational and numerical oracles for Schrodinger-Robertson, Fuchs-van de Graaf, and metrology."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def schrodinger_robertson_check(
    a: Sequence[Fraction], b: Sequence[Fraction], c: Sequence[Fraction], d: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Return (alpha^2 + beta^2, A * B) for complex inner product of u = a+ib and v = c+id."""
    if not a or not (len(a) == len(b) == len(c) == len(d)):
        raise ValueError("nonempty equal-length sequences required")
    norm_u_sq = sum(x * x + y * y for x, y in zip(a, b))
    norm_v_sq = sum(x * x + y * y for x, y in zip(c, d))
    alpha = sum(ai * ci + bi * di for ai, bi, ci, di in zip(a, b, c, d))
    beta = sum(ai * di - bi * ci for ai, bi, ci, di in zip(a, b, c, d))
    return alpha * alpha + beta * beta, norm_u_sq * norm_v_sq


def fuchs_van_de_graaf_bounds(p: Sequence[float], q: Sequence[float]) -> tuple[float, float, float]:
    """Return (1 - sqrt(F), TV(p, q), sqrt(1 - F)) for discrete distributions p, q."""
    if not p or len(p) != len(q):
        raise ValueError("nonempty equal-length distributions required")
    if any(x < 0.0 for x in p) or any(y < 0.0 for y in q):
        raise ValueError("probabilities must be nonnegative")
    if abs(sum(p) - 1.0) > 1e-9 or abs(sum(q) - 1.0) > 1e-9:
        raise ValueError("distributions must sum to 1")
    root_f = sum(math.sqrt(px * qx) for px, qx in zip(p, q))
    tv = 0.5 * sum(abs(px - qx) for px, qx in zip(p, q))
    return 1.0 - root_f, tv, math.sqrt(max(0.0, 1.0 - root_f * root_f))


def depolarizing_output_fidelity(depol_p: Fraction, dim_d: int, fid_in: Fraction) -> Fraction:
    """Return Pauli depolarizing channel output fidelity (1 - p) * F_in + p / d."""
    if not (0 < depol_p < 1) or dim_d < 2 or not (Fraction(1, dim_d) < fid_in <= 1):
        raise ValueError("invalid depolarizing channel parameters")
    return (Fraction(1, 1) - depol_p) * fid_in + depol_p / Fraction(dim_d, 1)
