"""Exact rational oracles for subspace principal angles, two-constraint minimum-norm edits and
Mahalanobis affine invariance.

All arithmetic is in :class:`fractions.Fraction`; nothing here uses floating point.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

Vector = Sequence[Fraction]
Matrix = Sequence[Sequence[Fraction]]


def dot(u: Vector, v: Vector) -> Fraction:
    """Exact Euclidean inner product of equal-length vectors."""
    if len(u) != len(v):
        raise ValueError("vectors must have equal length")
    return sum((Fraction(a) * Fraction(b) for a, b in zip(u, v)), Fraction(0))


def rank1_projector_frob_sq(u: Vector, v: Vector) -> Fraction:
    """Return ``2 * (1 - <u, v>^2)`` for unit vectors ``u, v`` (closed form)."""
    if not u or len(u) != len(v):
        raise ValueError("u and v must be nonempty and equal length")
    if dot(u, u) != 1 or dot(v, v) != 1:
        raise ValueError("u and v must be unit vectors")
    c = dot(u, v)
    return Fraction(2) * (Fraction(1) - c * c)


def projector(frame: Sequence[Vector]) -> list[list[Fraction]]:
    """Matrix ``sum_a u_a u_a^T`` of a family of vectors (an orthogonal projector when the
    family is orthonormal)."""
    if not frame:
        raise ValueError("frame must be nonempty")
    n = len(frame[0])
    if any(len(u) != n for u in frame):
        raise ValueError("frame vectors must have equal length")
    return [
        [sum((Fraction(u[i]) * Fraction(u[j]) for u in frame), Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def is_orthonormal(frame: Sequence[Vector]) -> bool:
    """True iff the vectors of ``frame`` are pairwise orthogonal unit vectors."""
    return all(
        dot(frame[a], frame[b]) == (1 if a == b else 0)
        for a in range(len(frame))
        for b in range(len(frame))
    )


def projector_frob_sq_direct(u_frame: Sequence[Vector], v_frame: Sequence[Vector]) -> Fraction:
    """Direct ``||P - Q||_F^2`` computed from the explicit projector matrices (the oracle)."""
    p, q = projector(u_frame), projector(v_frame)
    if len(p) != len(q):
        raise ValueError("frames must live in the same space")
    return sum(
        ((p[i][j] - q[i][j]) ** 2 for i in range(len(p)) for j in range(len(p))), Fraction(0)
    )


def projector_frob_sq_formula(u_frame: Sequence[Vector], v_frame: Sequence[Vector]) -> Fraction:
    """Closed form ``2k - 2 sum_{a,b} <u_a, v_b>^2`` for orthonormal ``k``-frames."""
    if len(u_frame) != len(v_frame):
        raise ValueError("frames must have equal size k")
    if not (is_orthonormal(u_frame) and is_orthonormal(v_frame)):
        raise ValueError("frames must be orthonormal")
    k = len(u_frame)
    cross = sum((dot(u, v) ** 2 for u in u_frame for v in v_frame), Fraction(0))
    return Fraction(2 * k) - 2 * cross


def householder_frame(w: Vector, k: int) -> list[list[Fraction]]:
    """First ``k`` columns of the rational Householder reflection ``I - 2 w w^T / w^T w``
    (an exactly orthonormal rational ``k``-frame)."""
    n = len(w)
    ww = dot(w, w)
    if ww == 0:
        raise ValueError("w must be nonzero")
    if not 1 <= k <= n:
        raise ValueError("need 1 <= k <= len(w)")
    cols = []
    for c in range(k):
        cols.append(
            [
                (Fraction(1) if i == c else Fraction(0)) - 2 * Fraction(w[i]) * Fraction(w[c]) / ww
                for i in range(n)
            ]
        )
    return cols


def two_donor_min_norm_sq(a: Fraction, b: Fraction, cosine_c: Fraction) -> Fraction:
    """Return ``(a^2 + b^2 - 2 a b c) / (1 - c^2)``, the minimum squared norm of ``w`` with
    ``<w,u> = a``, ``<w,v> = b`` for unit ``u, v`` with ``<u,v> = c``, ``c^2 < 1``."""
    if cosine_c * cosine_c >= 1:
        raise ValueError("cosine_c must satisfy c^2 < 1")
    return (a * a + b * b - 2 * a * b * cosine_c) / (1 - cosine_c * cosine_c)


def two_donor_min_norm_vector(u: Vector, v: Vector, a: Fraction, b: Fraction) -> list[Fraction]:
    """The minimizer ``w* = alpha u + beta v`` of the two-constraint problem."""
    if dot(u, u) != 1 or dot(v, v) != 1:
        raise ValueError("u and v must be unit vectors")
    c = dot(u, v)
    if c * c >= 1:
        raise ValueError("u and v must not be collinear")
    d = 1 - c * c
    alpha, beta = (a - b * c) / d, (b - a * c) / d
    return [alpha * x + beta * y for x, y in zip(u, v)]


def gram_schmidt_residual(u: Vector, v: Vector) -> tuple[list[Fraction], Fraction]:
    """Return ``(v_perp, ||v_perp||^2)`` for ``v_perp = v - <v,u> u``, ``u`` a unit vector."""
    if not u or len(u) != len(v):
        raise ValueError("u and v must be nonempty and equal length")
    if dot(u, u) != 1:
        raise ValueError("u must be a unit vector")
    proj = dot(u, v)
    perp = [y - proj * x for x, y in zip(u, v)]
    return perp, dot(perp, perp)


def collinear_blowup(c: Fraction) -> Fraction:
    """Minimum squared norm ``2 / (1 - c)`` for opposing constraints (1, -1), ``0 < c < 1``."""
    if not 0 < c < 1:
        raise ValueError("c must lie in (0, 1)")
    return Fraction(2) / (1 - c)


def mat_vec(m: Matrix, x: Vector) -> list[Fraction]:
    """Matrix-vector product."""
    return [dot(row, x) for row in m]


def mat_mul(a: Matrix, b: Matrix) -> list[list[Fraction]]:
    """Matrix product."""
    cols = list(zip(*b))
    return [[dot(row, col) for col in cols] for row in a]


def mat_inv(m: Matrix) -> list[list[Fraction]]:
    """Exact inverse by Gauss-Jordan elimination; raises ``ValueError`` if singular."""
    n = len(m)
    if any(len(r) != n for r in m):
        raise ValueError("matrix must be square")
    aug = [
        [Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
        for i, row in enumerate(m)
    ]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("matrix is singular")
        aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [x / p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def mahalanobis_sq(w: Matrix, x: Vector, z: Vector) -> Fraction:
    """Squared Mahalanobis distance ``||W (x - z)||^2`` (covariance inverse ``W^T W``)."""
    d = mat_vec(w, [Fraction(a) - Fraction(b) for a, b in zip(x, z)])
    return dot(d, d)


def whitened_cos_sq_and_sign(w: Matrix, x: Vector, z: Vector) -> tuple[Fraction, int]:
    """Return ``(cos^2, sign)`` of the whitened cosine ``<Wx, Wz> / (|Wx| |Wz|)``; exact."""
    wx, wz = mat_vec(w, x), mat_vec(w, z)
    nx, nz = dot(wx, wx), dot(wz, wz)
    if nx == 0 or nz == 0:
        raise ValueError("whitened vectors must be nonzero")
    ip = dot(wx, wz)
    return ip * ip / (nx * nz), (ip > 0) - (ip < 0)
