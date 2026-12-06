"""Exact certificates for Pareto multi-objective scalarization and rigid-body alignment geometry.

Exact rational arithmetic (``fractions.Fraction``) verifies:
- Bi-objective linear scalarization gap identity and blindness phase transition at ``t = 1/2``;
- Weighted Chebychev completeness, augmented Chebychev strict Pareto guarantee, and
  sufficient augmentation parameter ``epsilon <= gamma / m``;
- 2D Pareto hypervolume indicator, bounding-box ceiling, single-point improvement identity,
  and the strip-splitting insertion identity;
- Weighted centroid Pythagorean translation decomposition and coordinate/optimal RMSD
  triangle inequalities;
- ``sqrt(2)`` dRMSD-vs-RMSD ceiling with the translation-defect identity, finite-``N``
  off-diagonal constant ``2N/(N-1)``, even-``N`` equality witnesses, and the
  3D regular-tetrahedron chirality example (``dRMSD = 0``, ``SO(3)-RMSD = 2r``).
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def _as_fraction(x: Fraction | int) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int) and not isinstance(x, bool):
        return Fraction(x)
    raise TypeError(f"expected Fraction or int, got {type(x).__name__}")


def linear_scalarization_gap(
    t: Fraction | int, w1: Fraction | int, w2: Fraction | int
) -> dict[str, Fraction]:
    """Exact algebraic gap for ``(t, t)`` vs ``{(0, 1), (1, 0)}`` under linear weights ``(w1, w2)``."""
    tf = _as_fraction(t)
    w1f = _as_fraction(w1)
    w2f = _as_fraction(w2)
    lhs = w1f * tf + w2f * tf - min(w2f, w1f)
    rhs = (2 * tf - 1) * min(w1f, w2f) + tf * abs(w1f - w2f)
    return {
        "linear_val_mid": w1f * tf + w2f * tf,
        "best_corner_val": min(w2f, w1f),
        "gap": lhs,
        "identity_rhs": rhs,
        "lower_bound": (2 * tf - 1) * min(w1f, w2f),
    }


def chebychev_weights(
    f_star: Sequence[Fraction | int], utopia: Sequence[Fraction | int]
) -> list[Fraction]:
    """Inverse-margin positive weights ``w_i = 1 / (f*_i - z_i)`` for Chebychev completeness."""
    if not f_star or len(f_star) != len(utopia):
        raise ValueError("f_star and utopia must be non-empty sequences of equal length")
    weights: list[Fraction] = []
    for fi, zi in zip(f_star, utopia, strict=True):
        diff = _as_fraction(fi) - _as_fraction(zi)
        if diff <= 0:
            raise ValueError("utopia must strictly lower-bound every coordinate of f_star")
        weights.append(Fraction(1, 1) / diff)
    return weights


def chebychev_objective(
    point: Sequence[Fraction | int],
    utopia: Sequence[Fraction | int],
    weights: Sequence[Fraction | int],
    epsilon: Fraction | int = 0,
) -> Fraction:
    """Exact (augmented) weighted Chebychev objective ``max_i w_i(f_i - z_i) + eps * sum_i w_i(f_i - z_i)``."""
    if not point or not (len(point) == len(utopia) == len(weights)):
        raise ValueError("point, utopia, and weights must be non-empty sequences of equal length")
    eps = _as_fraction(epsilon)
    if eps < 0:
        raise ValueError("epsilon must be non-negative")
    terms: list[Fraction] = []
    for fi, zi, wi in zip(point, utopia, weights, strict=True):
        wf = _as_fraction(wi)
        if wf <= 0:
            raise ValueError("weights must be strictly positive")
        terms.append(wf * (_as_fraction(fi) - _as_fraction(zi)))
    return max(terms) + eps * sum(terms, Fraction(0))


def is_strictly_pareto(points: Sequence[Sequence[Fraction | int]], index: int) -> bool:
    """Check strict Pareto optimality of ``points[index]`` among ``points`` (minimization)."""
    if not (0 <= index < len(points)):
        raise ValueError("index out of range")
    target = [_as_fraction(v) for v in points[index]]
    for pt in points:
        cand = [_as_fraction(v) for v in pt]
        if len(cand) != len(target):
            raise ValueError("all points must have equal dimension")
        if all(c <= t for c, t in zip(cand, target, strict=True)) and any(
            c < t for c, t in zip(cand, target, strict=True)
        ):
            return False
    return True


def hypervolume_2d(
    front: Sequence[tuple[Fraction | int, Fraction | int]],
    ref: tuple[Fraction | int, Fraction | int],
) -> Fraction:
    """Exact 2D hypervolume of a sorted non-dominated front ``(a_i, b_i)`` inside ``ref = (r1, r2)``."""
    if not front:
        raise ValueError("front must be non-empty")
    r1 = _as_fraction(ref[0])
    r2 = _as_fraction(ref[1])
    pts = [(_as_fraction(a), _as_fraction(b)) for a, b in front]
    for i, (ai, bi) in enumerate(pts):
        if not (ai < r1 and bi < r2):
            raise ValueError("every front point must lie strictly inside reference box")
        if i > 0:
            if not (pts[i - 1][0] < ai and bi < pts[i - 1][1]):
                raise ValueError("front must have strictly increasing a and strictly decreasing b")
    total = Fraction(0)
    k = len(pts)
    for i in range(k):
        next_x = pts[i + 1][0] if i + 1 < k else r1
        total += (next_x - pts[i][0]) * (r2 - pts[i][1])
    return total


def hypervolume_2d_improvement_formula(
    front: Sequence[tuple[Fraction | int, Fraction | int]],
    ref: tuple[Fraction | int, Fraction | int],
    index: int,
    a_new: Fraction | int,
    b_new: Fraction | int,
) -> Fraction:
    """Strip-sum gain ``hv(updated) - hv(front)`` for replacing ``front[index]`` by ``(a_new, b_new)``.

    This is an identity for the strip sum of ``hypervolume_2d``; it equals the true hypervolume
    gain only when the updated front stays sorted (``a[index-1] < a_new``, ``b[index+1] < b_new``).
    """
    k = len(front)
    if not (0 <= index < k):
        raise ValueError("index out of range")
    r1 = _as_fraction(ref[0])
    r2 = _as_fraction(ref[1])
    aj = _as_fraction(front[index][0])
    bj = _as_fraction(front[index][1])
    an = _as_fraction(a_new)
    bn = _as_fraction(b_new)
    prev_b = _as_fraction(front[index - 1][1]) if index > 0 else r2
    next_x = _as_fraction(front[index + 1][0]) if index + 1 < k else r1
    return (aj - an) * (prev_b - bj) + (next_x - an) * (bj - bn)


def weighted_centroid(
    weights: Sequence[Fraction | int], cloud: Sequence[Sequence[Fraction | int]]
) -> list[Fraction]:
    """Exact weighted centroid ``sum_i w_i x_i`` in ``Q^d``."""
    if not weights or len(weights) != len(cloud):
        raise ValueError("weights and cloud must be non-empty sequences of equal length")
    ws = [_as_fraction(w) for w in weights]
    if any(w < 0 for w in ws) or sum(ws, Fraction(0)) != 1:
        raise ValueError("weights must be non-negative and sum to 1")
    dim = len(cloud[0])
    if dim == 0:
        raise ValueError("point dimension must be positive")
    out = [Fraction(0) for _ in range(dim)]
    for wi, pt in zip(ws, cloud, strict=True):
        if len(pt) != dim:
            raise ValueError("all points must have equal dimension")
        for c in range(dim):
            out[c] += wi * _as_fraction(pt[c])
    return out


def sq_norm(v: Sequence[Fraction | int]) -> Fraction:
    """Exact squared Euclidean norm ``sum_c v_c^2``."""
    return sum((_as_fraction(x) ** 2 for x in v), Fraction(0))


def weighted_rmsd_sq(
    weights: Sequence[Fraction | int],
    cloud_x: Sequence[Sequence[Fraction | int]],
    cloud_y: Sequence[Sequence[Fraction | int]],
) -> Fraction:
    """Exact weighted mean squared coordinate deviation ``sum_i w_i ||x_i - y_i||^2``."""
    if not weights or not (len(weights) == len(cloud_x) == len(cloud_y)):
        raise ValueError("weights, cloud_x, and cloud_y must have equal positive length")
    ws = [_as_fraction(w) for w in weights]
    if any(w < 0 for w in ws) or sum(ws, Fraction(0)) != 1:
        raise ValueError("weights must be non-negative and sum to 1")
    total = Fraction(0)
    for wi, xi, yi in zip(ws, cloud_x, cloud_y, strict=True):
        if len(xi) != len(yi):
            raise ValueError("point dimensions must match")
        diff = [_as_fraction(a) - _as_fraction(b) for a, b in zip(xi, yi, strict=True)]
        total += wi * sq_norm(diff)
    return total


def pairwise_disp_variance_sq(
    weights: Sequence[Fraction | int],
    cloud_x: Sequence[Sequence[Fraction | int]],
    cloud_y: Sequence[Sequence[Fraction | int]],
) -> Fraction:
    """Exact pairwise displacement variance ``sum_{i,j} w_i w_j ||(x_i - y_i) - (x_j - y_j)||^2``."""
    ws = [_as_fraction(w) for w in weights]
    deltas = [
        [_as_fraction(a) - _as_fraction(b) for a, b in zip(xi, yi, strict=True)]
        for xi, yi in zip(cloud_x, cloud_y, strict=True)
    ]
    total = Fraction(0)
    for wi, di in zip(ws, deltas, strict=True):
        for wj, dj in zip(ws, deltas, strict=True):
            diff = [a - b for a, b in zip(di, dj, strict=True)]
            total += wi * wj * sq_norm(diff)
    return total


def weighted_drmsd_sq_float(
    weights: Sequence[Fraction | int],
    cloud_x: Sequence[Sequence[Fraction | int]],
    cloud_y: Sequence[Sequence[Fraction | int]],
) -> float:
    """Floating-point evaluation of weighted all-pairs ``dRMSD^2``."""
    ws = [float(_as_fraction(w)) for w in weights]
    n = len(ws)
    total = 0.0
    for i in range(n):
        for j in range(n):
            d_x = math.sqrt(
                float(
                    sq_norm(
                        [
                            _as_fraction(a) - _as_fraction(b)
                            for a, b in zip(cloud_x[i], cloud_x[j], strict=True)
                        ]
                    )
                )
            )
            d_y = math.sqrt(
                float(
                    sq_norm(
                        [
                            _as_fraction(a) - _as_fraction(b)
                            for a, b in zip(cloud_y[i], cloud_y[j], strict=True)
                        ]
                    )
                )
            )
            total += ws[i] * ws[j] * (d_x - d_y) ** 2
    return total


def even_n_drmsd_attainment(k: int) -> dict[str, Fraction]:
    """Exact even-``N = 2k`` attainment certificate for ``dRMSD = sqrt(2) RMSD`` and off-diagonal ``sqrt(2N/(N-1))``."""
    if k < 1:
        raise ValueError("k must be at least 1")
    n = 2 * k
    w = [Fraction(1, n)] * n
    cloud_x = [[Fraction(0)] if i < k else [Fraction(2)] for i in range(n)]
    cloud_y = [[Fraction(1)] for _ in range(n)]
    rmsd2 = weighted_rmsd_sq(w, cloud_x, cloud_y)
    # All pairwise distances in 1D are exact integers here!
    raw_sum = Fraction(0)
    for i in range(n):
        for j in range(n):
            dx = abs(cloud_x[i][0] - cloud_x[j][0])
            dy = abs(cloud_y[i][0] - cloud_y[j][0])
            raw_sum += (dx - dy) ** 2
    drmsd2 = raw_sum / (n * n)
    drmsd_offdiag2 = raw_sum / (n * (n - 1))
    return {
        "n": Fraction(n),
        "rmsd_sq": rmsd2,
        "drmsd_sq": drmsd2,
        "drmsd_offdiag_sq": drmsd_offdiag2,
        "expected_offdiag_ratio": Fraction(2 * n, n - 1),
    }


def regular_tetrahedron(r: Fraction | int) -> list[list[Fraction]]:
    """Centered 3D regular tetrahedron vertices of scale ``r``."""
    rf = _as_fraction(r)
    if rf <= 0:
        raise ValueError("r must be strictly positive")
    return [
        [rf, rf, rf],
        [rf, -rf, -rf],
        [-rf, rf, -rf],
        [-rf, -rf, rf],
    ]


def so3_trace_identity_check(
    mat: Sequence[Sequence[Fraction | int]],
) -> dict[str, Fraction]:
    """Verify exact ``SO(3)`` algebraic trace identity ``(R11 + R22)^2 + (R12 - R21)^2 = (1 + R00)^2``."""
    if len(mat) != 3 or any(len(row) != 3 for row in mat):
        raise ValueError("mat must be a 3x3 matrix")
    r = [[_as_fraction(v) for v in row] for row in mat]
    lhs = (r[1][1] + r[2][2]) ** 2 + (r[1][2] - r[2][1]) ** 2
    rhs = (1 + r[0][0]) ** 2
    trace = r[0][0] + r[1][1] + r[2][2]
    det = (
        r[0][0] * (r[1][1] * r[2][2] - r[1][2] * r[2][1])
        - r[0][1] * (r[1][0] * r[2][2] - r[1][2] * r[2][0])
        + r[0][2] * (r[1][0] * r[2][1] - r[1][1] * r[2][0])
    )
    return {"lhs": lhs, "rhs": rhs, "trace": trace, "det": det}


def tetrahedron_mirror_rmsd_sq(
    r: Fraction | int,
    rot: Sequence[Sequence[Fraction | int]],
    translation: Sequence[Fraction | int] = (0, 0, 0),
) -> Fraction:
    """Exact coordinate ``RMSD^2`` between ``regTet(r)`` and ``rot @ (-regTet(r)) + translation``."""
    tet = regular_tetrahedron(r)
    rmat = [[_as_fraction(v) for v in row] for row in rot]
    tvec = [_as_fraction(v) for v in translation]
    if len(rmat) != 3 or any(len(row) != 3 for row in rmat) or len(tvec) != 3:
        raise ValueError("rot must be 3x3 and translation must have length 3")
    transformed = []
    for p in tet:
        mp = [-c for c in p]
        rp = [sum(rmat[i][j] * mp[j] for j in range(3)) + tvec[i] for i in range(3)]
        transformed.append(rp)
    return weighted_rmsd_sq([Fraction(1, 4)] * 4, tet, transformed)
