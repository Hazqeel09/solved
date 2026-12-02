"""Exact rational oracles for Cayley-Menger realizability, triangle closure, and pair expressivity."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def heron_16_area_sq(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    """Exact 16 * Area^2 = 2(a^2 b^2 + a^2 c^2 + b^2 c^2) - (a^4 + b^4 + c^4)."""
    if a < 0 or b < 0 or c < 0:
        raise ValueError("edge lengths must be nonnegative")
    return 2 * (a * a * b * b + a * a * c * c + b * b * c * c) - (a**4 + b**4 + c**4)


def det3(m: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact determinant of a 3x3 rational matrix."""
    if len(m) != 3 or any(len(row) != 3 for row in m):
        raise ValueError("matrix must be 3x3")
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def gram3(m: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact 3x3 Gram matrix G = M^T M."""
    if len(m) != 3 or any(len(row) != 3 for row in m):
        raise ValueError("matrix must be 3x3")
    return [
        [sum((m[k][i] * m[k][j] for k in range(3)), Fraction(0)) for j in range(3)]
        for i in range(3)
    ]


def triangle_tighten_bounds(
    l12: Fraction,
    u12: Fraction,
    l13: Fraction,
    u13: Fraction,
    l23: Fraction,
    u23: Fraction,
) -> tuple[Fraction, Fraction]:
    """One step of triangle-inequality interval tightening for pair (1, 2) via node 3."""
    if l12 > u12 or l13 > u13 or l23 > u23:
        raise ValueError("lower bounds must not exceed upper bounds")
    new_u = min(u12, u13 + u23)
    new_l = max(l12, l13 - u23, l23 - u13)
    return new_l, new_u


def rank1_identity_frob_sq(
    a: Sequence[Fraction], b: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Return (||I_2 - a b^T||_F^2, exact excess over 1) for 2D vectors a, b."""
    if len(a) != 2 or len(b) != 2:
        raise ValueError("a and b must have length 2")
    frob_sq = (
        (1 - a[0] * b[0]) ** 2 + (a[0] * b[1]) ** 2 + (a[1] * b[0]) ** 2 + (1 - a[1] * b[1]) ** 2
    )
    excess = (1 - a[0] * b[0] - a[1] * b[1]) ** 2 + (a[0] * b[1] - a[1] * b[0]) ** 2
    return frob_sq, excess


def min_interface_contacts(k_req: Fraction, k_bond: Fraction) -> Fraction:
    """Exact real lower bound K_req / k_bond on required cross-interface contacts."""
    if k_bond <= 0 or k_req < 0:
        raise ValueError("k_bond must be positive and k_req nonnegative")
    return k_req / k_bond
