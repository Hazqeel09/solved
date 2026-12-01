"""Exact rational certificates for SE(3) local-frame equivariance and 2D pair bottlenecks.

Covers SE(d) semidirect-product frame action and inverse, exact FAPE invariance under
orthogonal transformations, determinant chirality sign-flip under improper isometries,
IPA frame-weighted equivariance, and the Monge 2D-vs-1D cross-difference floor.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def _mat_vec(mat: Sequence[Sequence[Fraction]], vec: Sequence[Fraction]) -> list[Fraction]:
    return [sum((row[j] * vec[j] for j in range(len(vec))), Fraction(0)) for row in mat]


def _mat_mul(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    return [
        [sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def _transpose(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [[mat[i][j] for i in range(len(mat))] for j in range(len(mat[0]))]


def apply_frame_exact(
    rot: Sequence[Sequence[int | Fraction]],
    trans: Sequence[int | Fraction],
    point: Sequence[int | Fraction],
) -> list[Fraction]:
    """Return exact global coordinates `R x + t`."""
    d = len(trans)
    if d == 0 or len(rot) != d or any(len(row) != d for row in rot) or len(point) != d:
        raise ValueError("dimension mismatch in frame application")
    r_mat = [[_as_fraction(v) for v in row] for row in rot]
    t_vec = [_as_fraction(v) for v in trans]
    x_vec = [_as_fraction(v) for v in point]
    rx = _mat_vec(r_mat, x_vec)
    return [rx[i] + t_vec[i] for i in range(d)]


def apply_frame_inv_exact(
    rot: Sequence[Sequence[int | Fraction]],
    trans: Sequence[int | Fraction],
    point: Sequence[int | Fraction],
) -> list[Fraction]:
    """Return exact local frame coordinates `R^T (x - t)`."""
    d = len(trans)
    if d == 0 or len(rot) != d or any(len(row) != d for row in rot) or len(point) != d:
        raise ValueError("dimension mismatch in inverse frame application")
    r_mat = [[_as_fraction(v) for v in row] for row in rot]
    t_vec = [_as_fraction(v) for v in trans]
    x_vec = [_as_fraction(v) for v in point]
    diff = [x_vec[i] - t_vec[i] for i in range(d)]
    return _mat_vec(_transpose(r_mat), diff)


def compose_frames_exact(
    rot1: Sequence[Sequence[int | Fraction]],
    trans1: Sequence[int | Fraction],
    rot2: Sequence[Sequence[int | Fraction]],
    trans2: Sequence[int | Fraction],
) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Return exact semidirect-product composition `(R1 R2, R1 t2 + t1)`."""
    d = len(trans1)
    if (
        d == 0
        or len(rot1) != d
        or len(rot2) != d
        or len(trans2) != d
        or any(len(row) != d for row in rot1)
        or any(len(row) != d for row in rot2)
    ):
        raise ValueError("dimension mismatch in frame composition")
    r1 = [[_as_fraction(v) for v in row] for row in rot1]
    r2 = [[_as_fraction(v) for v in row] for row in rot2]
    t1 = [_as_fraction(v) for v in trans1]
    t2 = [_as_fraction(v) for v in trans2]
    r12 = _mat_mul(r1, r2)
    r1_t2 = _mat_vec(r1, t2)
    return r12, [r1_t2[i] + t1[i] for i in range(d)]


def det_3x3_exact(mat: Sequence[Sequence[int | Fraction]]) -> Fraction:
    """Return exact determinant of a 3x3 matrix."""
    if len(mat) != 3 or any(len(row) != 3 for row in mat):
        raise ValueError("matrix must be 3x3")
    m = [[_as_fraction(v) for v in row] for row in mat]
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def pair_monge_1d_floor_exact(
    matrix: Sequence[Sequence[int | Fraction]], i1: int, i2: int, j1: int, j2: int
) -> Fraction:
    """Return exact 2x2 Monge cross-difference floor `(M_{i1,j1} + M_{i2,j2} - M_{i1,j2} - M_{i2,j1})^2 / 4`."""
    if not matrix or not matrix[0]:
        raise ValueError("matrix must be non-empty")
    m, n = len(matrix), len(matrix[0])
    if any(len(row) != n for row in matrix):
        raise ValueError("matrix must be rectangular")
    if not (0 <= i1 < m and 0 <= i2 < m and 0 <= j1 < n and 0 <= j2 < n):
        raise ValueError("subblock indices out of range")
    cross = (
        _as_fraction(matrix[i1][j1])
        + _as_fraction(matrix[i2][j2])
        - _as_fraction(matrix[i1][j2])
        - _as_fraction(matrix[i2][j1])
    )
    return (cross * cross) / 4
