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


# ---------------------------------------------------------------------------
# FAPE (squared, exact), IPA logits (exact) and softmax attention (mpmath)
# ---------------------------------------------------------------------------

Vec = Sequence[int | Fraction]
Mat = Sequence[Sequence[int | Fraction]]


def sq_norm_exact(vec: Sequence[Fraction]) -> Fraction:
    """Exact squared Euclidean norm."""
    return sum((v * v for v in vec), Fraction(0))


def fape_squared_terms_exact(
    pred_rots: Sequence[Mat],
    pred_trans: Sequence[Vec],
    pred_points: Sequence[Vec],
    true_rots: Sequence[Mat],
    true_trans: Sequence[Vec],
    true_points: Sequence[Vec],
    clamp: int | Fraction,
    eps: int | Fraction,
) -> list[list[Fraction]]:
    """Squares of the clamped FAPE terms `min(c, sqrt(|T_i^-1 x_j - T^_i^-1 x^_j|^2 + eps))`.

    Squaring is a monotone bijection on the nonnegative reals, so
    `min(c, sqrt(s))^2 = min(c^2, s)` exactly, which keeps the computation rational.
    """
    c = _as_fraction(clamp)
    e = _as_fraction(eps)
    if c < 0 or e < 0:
        raise ValueError("clamp and eps must be non-negative")
    if len(pred_rots) != len(pred_trans) or len(true_rots) != len(true_trans):
        raise ValueError("frame lists must match in length")
    if len(pred_rots) != len(true_rots) or len(pred_points) != len(true_points):
        raise ValueError("predicted and true sets must have equal sizes")
    out: list[list[Fraction]] = []
    for ri, ti, rti, tti in zip(pred_rots, pred_trans, true_rots, true_trans, strict=True):
        row = []
        for x, xt in zip(pred_points, true_points, strict=True):
            a = apply_frame_inv_exact(ri, ti, x)
            b = apply_frame_inv_exact(rti, tti, xt)
            row.append(min(c * c, sq_norm_exact([a[k] - b[k] for k in range(len(a))]) + e))
        out.append(row)
    return out


def ipa_logits_exact(
    rots: Sequence[Mat],
    trans: Sequence[Vec],
    qs: Sequence[Vec],
    ks: Sequence[Vec],
    bias: Sequence[Sequence[int | Fraction]],
    qp: Sequence[Sequence[Vec]],
    kp: Sequence[Sequence[Vec]],
    alpha: int | Fraction,
    gamma: int | Fraction,
) -> list[list[Fraction]]:
    """Exact IPA logits `l_ij = alpha <qs_i, ks_j> + b_ij - gamma sum_p |T_i qp_i^p - T_j kp_j^p|^2`.

    `qp[i]`, `kp[j]` are the local query/key points of residue `i`, `j`; `T_i = (rots[i], trans[i])`.
    """
    n = len(rots)
    if not (len(trans) == len(qs) == len(ks) == len(qp) == len(kp) == len(bias) == n) or n == 0:
        raise ValueError("all per-residue inputs must be non-empty and of equal length")
    if any(len(row) != n for row in bias):
        raise ValueError("bias must be n x n")
    al, ga = _as_fraction(alpha), _as_fraction(gamma)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            dot = sum(
                (_as_fraction(a) * _as_fraction(b) for a, b in zip(qs[i], ks[j])), Fraction(0)
            )
            dist = Fraction(0)
            for pq, pk in zip(qp[i], kp[j], strict=True):
                gq = apply_frame_exact(rots[i], trans[i], pq)
                gk = apply_frame_exact(rots[j], trans[j], pk)
                dist += sq_norm_exact([gq[k] - gk[k] for k in range(len(gq))])
            row.append(al * dot + _as_fraction(bias[i][j]) - ga * dist)
        out.append(row)
    return out


def softmax_mp(row: Sequence[Fraction], dps: int = 60) -> list:
    """Softmax of a row of exact logits at `dps` decimal digits (mpmath, non-certificate)."""
    import mpmath

    if not row:
        raise ValueError("row must be non-empty")
    with mpmath.workdps(dps):
        zs = [mpmath.mpf(z.numerator) / mpmath.mpf(z.denominator) for z in row]
        m = max(zs)
        ex = [mpmath.exp(z - m) for z in zs]
        tot = sum(ex)
        return [e / tot for e in ex]


def ipa_global_output_mp(
    weights: Sequence,
    rots: Sequence[Mat],
    trans: Sequence[Vec],
    value_points: Sequence[Vec],
    dps: int = 60,
) -> list:
    """`o = sum_j a_j T_j v_j` for one residue and one value point per residue (mpmath)."""
    import mpmath

    if not (len(weights) == len(rots) == len(trans) == len(value_points)):
        raise ValueError("inputs must have equal length")
    d = len(trans[0])
    with mpmath.workdps(dps):
        acc = [mpmath.mpf(0)] * d
        for w, r, t, v in zip(weights, rots, trans, value_points):
            g = apply_frame_exact(r, t, v)
            acc = [
                acc[k] + w * mpmath.mpf(g[k].numerator) / mpmath.mpf(g[k].denominator)
                for k in range(d)
            ]
        return acc


def pair_monge_linf_floor_exact(
    matrix: Sequence[Sequence[int | Fraction]], i1: int, i2: int, j1: int, j2: int
) -> Fraction:
    """Exact `|Delta| / 4`, the l-infinity floor for additive `f(i) + g(j)` fits on the block."""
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
    return abs(cross) / 4
