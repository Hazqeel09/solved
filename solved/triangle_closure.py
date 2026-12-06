"""Exact rational oracles for Heron/Cayley-Menger identities, triangle closure, and rank-one distance to the identity."""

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


def det_gauss(matrix: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact determinant of a square rational matrix by fraction-exact Gaussian elimination."""
    n = len(matrix)
    if n == 0 or any(len(row) != n for row in matrix):
        raise ValueError("matrix must be square and non-empty")
    a = [[Fraction(x) for x in row] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col] != 0), None)
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        det *= a[col][col]
        for r in range(col + 1, n):
            factor = a[r][col] / a[col][col]
            for c in range(col, n):
                a[r][c] -= factor * a[col][c]
    return det


def cayley_menger_det_three_points(x: Fraction, y: Fraction, z: Fraction) -> Fraction:
    """Bordered Cayley-Menger determinant for squared edges x = a^2, y = b^2, z = c^2.

    Computed by Gaussian elimination on the 4x4 matrix (not from the closed form).
    """
    zero, one = Fraction(0), Fraction(1)
    return det_gauss(
        [
            [zero, one, one, one],
            [one, zero, z, y],
            [one, z, zero, x],
            [one, y, x, zero],
        ]
    )


def planar_twice_signed_area(
    p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction], r: tuple[Fraction, Fraction]
) -> Fraction:
    """cross = (q1-p1)(r2-p2) - (q2-p2)(r1-p1), twice the signed area of triangle pqr."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def squared_dist(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> Fraction:
    """Squared Euclidean distance in the plane."""
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
