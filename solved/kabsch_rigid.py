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
