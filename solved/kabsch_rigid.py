"""Exact Kabsch-Umeyama Procrustes rigidity, SO(3) chiral 4*sigma_min gap, and centroid decoupling."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def mat_vec(m: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> list[Fraction]:
    """Exact rational matrix-vector product."""
    return [sum(row[j] * v[j] for j in range(len(v))) for row in m]


def kabsch_aligned_sq_error(
    rot: Sequence[Sequence[Fraction]],
    xs: Sequence[Sequence[Fraction]],
    ys: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, Fraction]:
    """Return exact (direct_sq_err, trace_formula_sq_err) for orthogonal R."""
    if not xs or len(xs) != len(ys):
        raise ValueError("xs and ys must be non-empty of equal length")
    d = len(xs[0])
    if len(rot) != d or any(len(r) != d for r in rot):
        raise ValueError("rot must be d x d matching point dimension")
    direct = Fraction(0)
    sum_x2 = Fraction(0)
    sum_y2 = Fraction(0)
    cross = Fraction(0)
    for x, y in zip(xs, ys, strict=True):
        rx = mat_vec(rot, x)
        direct += sum((rx[k] - y[k]) ** 2 for k in range(d))
        sum_x2 += sum(x[k] ** 2 for k in range(d))
        sum_y2 += sum(y[k] ** 2 for k in range(d))
        cross += sum(rx[k] * y[k] for k in range(d))
    return direct, sum_x2 + sum_y2 - 2 * cross


def so3_chiral_trace_and_gap(
    q: Sequence[Sequence[Fraction]], sigma1: Fraction, sigma2: Fraction, sigma3: Fraction
) -> dict[str, Fraction]:
    """Verify exact SO(3) trace identity, Q00 + Q11 - Q22 <= 1, and chiral 4*sigma3 gap."""
    if len(q) != 3 or any(len(r) != 3 for r in q):
        raise ValueError("q must be 3x3")
    if not (sigma1 >= sigma2 >= sigma3 >= 0):
        raise ValueError("singular values must satisfy sigma1 >= sigma2 >= sigma3 >= 0")
    tr = q[0][0] + q[1][1] + q[2][2]
    lhs_id = (1 - q[0][0] - q[1][1] + q[2][2]) * (1 + tr)
    rhs_id = (q[1][0] - q[0][1]) ** 2
    chiral_trace = sigma1 * q[0][0] + sigma2 * q[1][1] - sigma3 * q[2][2]
    so3_ceiling = sigma1 + sigma2 - sigma3
    o3_ceiling = sigma1 + sigma2 + sigma3
    return {
        "lhs_id": lhs_id,
        "rhs_id": rhs_id,
        "diag_comb": q[0][0] + q[1][1] - q[2][2],
        "chiral_trace": chiral_trace,
        "so3_ceiling": so3_ceiling,
        "sq_err_gap": 2 * (o3_ceiling - so3_ceiling),
    }


def centroid_translation_decomposition(
    rot: Sequence[Sequence[Fraction]],
    xs: Sequence[Sequence[Fraction]],
    ys: Sequence[Sequence[Fraction]],
    trans: Sequence[Fraction],
) -> tuple[Fraction, Fraction]:
    """Return exact (full_sq_err, centered_sq_err + N * ||t - t*||^2)."""
    if not xs or len(xs) != len(ys):
        raise ValueError("xs and ys must be non-empty of equal length")
    n = len(xs)
    d = len(xs[0])
    xbar = [sum(x[k] for x in xs) / n for k in range(d)]
    ybar = [sum(y[k] for y in ys) / n for k in range(d)]
    rxbar = mat_vec(rot, xbar)
    t_star = [ybar[k] - rxbar[k] for k in range(d)]
    full = Fraction(0)
    centered = Fraction(0)
    for x, y in zip(xs, ys, strict=True):
        rx = mat_vec(rot, x)
        full += sum((rx[k] + trans[k] - y[k]) ** 2 for k in range(d))
        rxc = mat_vec(rot, [x[k] - xbar[k] for k in range(d)])
        centered += sum((rxc[k] - (y[k] - ybar[k])) ** 2 for k in range(d))
    t_excess = n * sum((trans[k] - t_star[k]) ** 2 for k in range(d))
    return full, centered + t_excess


# ---------------------------------------------------------------------------
# O(3) versus SO(3) Procrustes optima (Kabsch 1976/1978, Umeyama 1991)
# ---------------------------------------------------------------------------

Matrix3 = list[list[Fraction]]


def mat_mul3(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> Matrix3:
    """Exact product of two 3x3 matrices."""
    if len(a) != 3 or len(b) != 3 or any(len(r) != 3 for r in a) or any(len(r) != 3 for r in b):
        raise ValueError("both matrices must be 3x3")
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def transpose3(a: Sequence[Sequence[Fraction]]) -> Matrix3:
    """Transpose of a 3x3 matrix."""
    if len(a) != 3 or any(len(r) != 3 for r in a):
        raise ValueError("matrix must be 3x3")
    return [[a[j][i] for j in range(3)] for i in range(3)]


def det3(a: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact determinant of a 3x3 matrix."""
    if len(a) != 3 or any(len(r) != 3 for r in a):
        raise ValueError("matrix must be 3x3")
    return (
        a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
        - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
        + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])
    )


def trace3(a: Sequence[Sequence[Fraction]]) -> Fraction:
    """Trace of a 3x3 matrix."""
    return a[0][0] + a[1][1] + a[2][2]


def is_orthogonal3(a: Sequence[Sequence[Fraction]]) -> bool:
    """Exact test of `a^T a = I`."""
    prod = mat_mul3(transpose3(a), a)
    return all(prod[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3))


def quaternion_rotation(w: int, x: int, y: int, z: int) -> Matrix3:
    """Exact rational proper rotation of the (nonzero) integer quaternion `w + xi + yj + zk`."""
    n = w * w + x * x + y * y + z * z
    if n == 0:
        raise ValueError("quaternion must be nonzero")
    f = Fraction
    return [
        [f(w * w + x * x - y * y - z * z, n), f(2 * (x * y - w * z), n), f(2 * (x * z + w * y), n)],
        [f(2 * (x * y + w * z), n), f(w * w - x * x + y * y - z * z, n), f(2 * (y * z - w * x), n)],
        [f(2 * (x * z - w * y), n), f(2 * (y * z + w * x), n), f(w * w - x * x - y * y + z * z, n)],
    ]


def _dz() -> Matrix3:
    return [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1)],
    ]


def cross_covariance(xs: Sequence[Sequence[Fraction]], ys: Sequence[Sequence[Fraction]]) -> Matrix3:
    """`A = sum_i x_i y_i^T` for 3-D point clouds (exact)."""
    if not xs or len(xs) != len(ys) or any(len(p) != 3 for p in xs) or any(len(p) != 3 for p in ys):
        raise ValueError("xs and ys must be non-empty lists of 3-D points of equal length")
    return [[sum(x[i] * y[j] for x, y in zip(xs, ys)) for j in range(3)] for i in range(3)]


def sq_error_3d(
    rot: Sequence[Sequence[Fraction]],
    xs: Sequence[Sequence[Fraction]],
    ys: Sequence[Sequence[Fraction]],
) -> Fraction:
    """`sum_i ||R x_i - y_i||^2` computed directly from the points."""
    total = Fraction(0)
    for x, y in zip(xs, ys, strict=True):
        rx = mat_vec(rot, x)
        total += sum((rx[k] - y[k]) ** 2 for k in range(3))
    return total


def procrustes_optima_from_svd(
    u: Sequence[Sequence[Fraction]],
    v: Sequence[Sequence[Fraction]],
    sigmas: Sequence[Fraction],
) -> dict[str, object]:
    """Optimal rotations for `A = U diag(sigma) V^T` over O(3) and over SO(3).

    Requires `U, V` orthogonal and `sigma1 >= sigma2 >= sigma3 >= 0`.  The optimiser of
    `tr(R A)` over O(3) is `R_o = V U^T`.  If `det U det V = -1` (improper `R_o`), the
    optimiser over SO(3) is `R_s = V diag(1,1,-1) U^T` with trace `s1 + s2 - s3`, so the trace
    gap is `2 s3` and the squared-error gap `4 s3`; if `det U det V = +1`, `R_o` is proper and the
    two optima coincide.  Returns the matrices, the traces computed from the matrices, and the
    determinant sign.  (The singular value decomposition itself is an input here.)
    """
    s1, s2, s3 = (Fraction(s) for s in sigmas)
    if not (s1 >= s2 >= s3 >= 0):
        raise ValueError("singular values must satisfy sigma1 >= sigma2 >= sigma3 >= 0")
    if not (is_orthogonal3(u) and is_orthogonal3(v)):
        raise ValueError("U and V must be orthogonal")
    zero = Fraction(0)
    sig = [[s1, zero, zero], [zero, s2, zero], [zero, zero, s3]]
    a = mat_mul3(mat_mul3(u, sig), transpose3(v))
    sign = det3(u) * det3(v)
    r_o = mat_mul3(v, transpose3(u))
    if sign == 1:
        r_s = r_o
    else:
        r_s = mat_mul3(mat_mul3(v, _dz()), transpose3(u))
    return {
        "A": a,
        "det_sign": sign,
        "R_o3": r_o,
        "R_so3": r_s,
        "trace_o3": trace3(mat_mul3(r_o, a)),
        "trace_so3": trace3(mat_mul3(r_s, a)),
    }
