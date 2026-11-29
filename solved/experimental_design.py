"""Exact and numerical certificates for active experimental design optimality.

Implements the exact algebraic identities, information-geometric inequalities,
and small-instance oracles corresponding to ``results/active-design-optimality``
and ``formal/Formal/Stats/ExperimentalDesign.lean``:

- Exact rational (``Fraction``) matrix determinant, inverse, rank-1 outer
  product, quadratic form, and Sherman--Morrison update.
- Exact 2-candidate correlation determinant ratio ``(1 + s1)(1 + s2) - c^2``
  and equicorrelated ``k``-candidate batch determinant
  ``(1 + (1 - rho) s)^(k - 1) * (1 + (1 + (k - 1) rho) s)``.
- Fedorov--Wynn / Frank--Wolfe D-optimal design solver with explicit
  Kiefer--Wolfowitz G-optimality duality gap ``max_x phi(x)^T M(w)^(-1) phi(x) - d``.
- Exact A-optimality / D-optimality / Fisher-trace chain verification.
- Exact greedy vs. brute-force subset selection oracle for Gaussian mutual
  information verifying the Nemhauser--Wolsey--Fisher finite-``k`` and
  ``1 - 1/e`` optimality ratios.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

Number = Fraction | int


def _to_frac(value: Number) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


def mat_mul_exact(
    a: Sequence[Sequence[Number]],
    b: Sequence[Sequence[Number]],
) -> list[list[Fraction]]:
    """Exact rational matrix multiplication."""
    if not a or not b:
        raise ValueError("matrices must be non-empty")
    m = len(a)
    p = len(a[0])
    if len(b) != p:
        raise ValueError("incompatible matrix dimensions")
    n = len(b[0])
    a_f = [[_to_frac(x) for x in row] for row in a]
    b_f = [[_to_frac(x) for x in row] for row in b]
    return [
        [sum((a_f[i][k] * b_f[k][j] for k in range(p)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_add_exact(
    a: Sequence[Sequence[Number]],
    b: Sequence[Sequence[Number]],
) -> list[list[Fraction]]:
    """Exact rational matrix addition."""
    if len(a) != len(b) or any(len(r1) != len(r2) for r1, r2 in zip(a, b, strict=True)):
        raise ValueError("matrix dimensions must match")
    return [
        [_to_frac(x) + _to_frac(y) for x, y in zip(r1, r2, strict=True)]
        for r1, r2 in zip(a, b, strict=True)
    ]


def rank_one_exact(v: Sequence[Number]) -> list[list[Fraction]]:
    """Exact rank-1 outer product ``v v^T``."""
    vf = [_to_frac(x) for x in v]
    return [[vi * vj for vj in vf] for vi in vf]


def mat_vec_exact(
    a: Sequence[Sequence[Number]],
    v: Sequence[Number],
) -> list[Fraction]:
    """Exact matrix-vector product ``A v``."""
    vf = [_to_frac(x) for x in v]
    if any(len(row) != len(vf) for row in a):
        raise ValueError("incompatible matrix and vector dimensions")
    return [
        sum((_to_frac(aij) * vj for aij, vj in zip(row, vf, strict=True)), Fraction(0)) for row in a
    ]


def quad_form_exact(
    a: Sequence[Sequence[Number]],
    u: Sequence[Number],
    v: Sequence[Number],
) -> Fraction:
    """Exact bilinear/quadratic form ``u^T A v``."""
    av = mat_vec_exact(a, v)
    uf = [_to_frac(x) for x in u]
    if len(uf) != len(av):
        raise ValueError("incompatible vector length")
    return sum((ui * avi for ui, avi in zip(uf, av, strict=True)), Fraction(0))


def mat_det_and_inv_exact(
    a: Sequence[Sequence[Number]],
) -> tuple[Fraction, list[list[Fraction]]]:
    """Exact determinant and inverse via Gauss--Jordan elimination over ``Q``."""
    n = len(a)
    if n == 0 or any(len(row) != n for row in a):
        raise ValueError("matrix must be non-empty square")
    aug = [
        [_to_frac(a[i][j]) for j in range(n)]
        + [Fraction(1) if i == j else Fraction(0) for j in range(n)]
        for i in range(n)
    ]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if aug[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            raise ValueError("matrix is singular")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
            det = -det
        piv_val = aug[col][col]
        det *= piv_val
        aug[col] = [x / piv_val for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0:
                factor = aug[row][col]
                aug[row] = [aug[row][j] - factor * aug[col][j] for j in range(2 * n)]
    inv = [row[n:] for row in aug]
    return det, inv


def sherman_morrison_exact(
    a_inv: Sequence[Sequence[Number]],
    v: Sequence[Number],
) -> tuple[list[list[Fraction]], Fraction]:
    """Exact Sherman--Morrison update ``(A + v v^T)^(-1)`` and leverage ``s = v^T A^(-1) v``."""
    ainv_f = [[_to_frac(x) for x in row] for row in a_inv]
    n = len(ainv_f)
    if n == 0 or any(len(row) != n for row in ainv_f) or len(v) != n:
        raise ValueError("dimensions must match")
    w = mat_vec_exact(ainv_f, v)
    s = sum((_to_frac(vi) * wi for vi, wi in zip(v, w, strict=True)), Fraction(0))
    denom = Fraction(1) + s
    if denom == 0:
        raise ValueError("singular rank-1 update: 1 + v^T A^(-1) v = 0")
    updated = [[ainv_f[i][j] - (w[i] * w[j]) / denom for j in range(n)] for i in range(n)]
    return updated, s


def two_candidate_det_ratio_exact(
    s1: Number,
    s2: Number,
    c: Number,
) -> Fraction:
    """Exact 2-candidate determinant ratio ``(1 + s1)(1 + s2) - c^2``."""
    s1_f, s2_f, c_f = _to_frac(s1), _to_frac(s2), _to_frac(c)
    return (Fraction(1) + s1_f) * (Fraction(1) + s2_f) - c_f * c_f


def equicorrelated_det_exact(k: int, s: Number, rho: Number) -> Fraction:
    """Exact determinant ``det(I_k + K(s, rho))`` of an equicorrelated batch.

    Returns ``(1 + (1 - rho) s)^(k - 1) * (1 + (1 + (k - 1) rho) s)``.
    """
    if k < 1:
        raise ValueError("k must be >= 1")
    s_f = _to_frac(s)
    rho_f = _to_frac(rho)
    if s_f <= 0:
        raise ValueError("s must be > 0")
    alpha = Fraction(1) + (Fraction(1) - rho_f) * s_f
    if alpha <= 0:
        raise ValueError("requires 1 + (1 - rho) s > 0")
    top = Fraction(1) + (Fraction(1) + Fraction(k - 1) * rho_f) * s_f
    return (alpha ** (k - 1)) * top


def equicorrelated_batch_mi(k: int, s: float, rho: float) -> float:
    """Exact Gaussian mutual information ``(1/2) ln det(I_k + K(s, rho))``."""
    if k < 1:
        raise ValueError("k must be >= 1")
    if s <= 0.0:
        raise ValueError("s must be > 0")
    alpha = 1.0 + (1.0 - rho) * s
    top = 1.0 + (1.0 + (k - 1) * rho) * s
    if alpha <= 0.0 or top <= 0.0:
        raise ValueError("Gram matrix I_k + K(s, rho) is not positive definite")
    return 0.5 * ((k - 1) * math.log(alpha) + math.log(top))


def effective_independent_batch_size(k: int, s: float, rho: float) -> float:
    """Equivalent number of independent (``rho = 0``) draws with the same MI.

    Defined as ``I(k, s, rho) / I(1, s, 0) = ln det(I_k + K(s, rho)) / ln(1 + s)``.
    """
    mi = equicorrelated_batch_mi(k, s, rho)
    unit_mi = 0.5 * math.log1p(s)
    return mi / unit_mi


def info_matrix_float(
    features: Sequence[Sequence[float]],
    weights: Sequence[float],
) -> list[list[float]]:
    """Compute ``M(w) = sum_i w_i phi_i phi_i^T`` in floating point."""
    if not features or len(features) != len(weights):
        raise ValueError("features and weights must be non-empty of equal length")
    d = len(features[0])
    if d == 0 or any(len(phi) != d for phi in features):
        raise ValueError("all feature vectors must have the same positive dimension")
    mat = [[0.0] * d for _ in range(d)]
    for phi, wi in zip(features, weights, strict=True):
        if wi == 0.0:
            continue
        for r in range(d):
            wpr = wi * phi[r]
            for c in range(d):
                mat[r][c] += wpr * phi[c]
    return mat


def _mat_det_and_inv_float(a: Sequence[Sequence[float]]) -> tuple[float, list[list[float]]]:
    n = len(a)
    aug = [
        [float(a[i][j]) for j in range(n)] + [1.0 if i == j else 0.0 for j in range(n)]
        for i in range(n)
    ]
    det = 1.0
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[pivot][col]) < 1e-15:
            raise ValueError("information matrix is numerically singular")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
            det = -det
        piv_val = aug[col][col]
        det *= piv_val
        inv_piv = 1.0 / piv_val
        aug[col] = [x * inv_piv for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0.0:
                factor = aug[row][col]
                aug[row] = [aug[row][j] - factor * aug[col][j] for j in range(2 * n)]
    return det, [row[n:] for row in aug]


def _quad_form_float(a: Sequence[Sequence[float]], v: Sequence[float]) -> float:
    total = 0.0
    for i, vi in enumerate(v):
        row = a[i]
        total += vi * sum(row[j] * v[j] for j in range(len(v)))
    return total


@dataclass(frozen=True)
class KieferWolfowitzResult:
    """Certificate from Fedorov--Wynn D-optimal design optimization."""

    weights: tuple[float, ...]
    log_det: float
    leverages: tuple[float, ...]
    max_leverage: float
    dimension: int
    duality_gap: float
    iterations: int


def solve_d_optimal_design(
    features: Sequence[Sequence[float]],
    tol: float = 1e-10,
    max_iter: int = 5000,
) -> KieferWolfowitzResult:
    """Solve D-optimal design over a finite feature set via Titterington--Fedorov updates.

    Uses Titterington's (1976) multiplicative update ``w_i <- w_i * (q_i / d)``,
    which preserves the simplex exactly by the Kiefer--Wolfowitz trace identity
    ``sum_i w_i q_i = d`` and monotonically increases ``ln det M(w)``, certifying
    global D/G-optimality via the duality gap ``max_x q(x) - d <= tol``.
    """
    m = len(features)
    if m == 0:
        raise ValueError("features must be non-empty")
    d = len(features[0])
    if d == 0 or any(len(phi) != d for phi in features):
        raise ValueError("invalid feature dimensions")
    weights = [1.0 / m] * m
    iterations = 0
    for it in range(1, max_iter + 1):
        iterations = it
        info = info_matrix_float(features, weights)
        det, inv = _mat_det_and_inv_float(info)
        leverages = [_quad_form_float(inv, phi) for phi in features]
        q_max = max(leverages)
        gap = q_max - float(d)
        if gap <= tol:
            return KieferWolfowitzResult(
                weights=tuple(weights),
                log_det=math.log(det),
                leverages=tuple(leverages),
                max_leverage=q_max,
                dimension=d,
                duality_gap=gap,
                iterations=iterations,
            )
        new_weights = [w * (q / float(d)) for w, q in zip(weights, leverages, strict=True)]
        total = sum(new_weights)
        weights = [w / total for w in new_weights]
    info = info_matrix_float(features, weights)
    det, inv = _mat_det_and_inv_float(info)
    leverages = [_quad_form_float(inv, phi) for phi in features]
    q_max = max(leverages)
    return KieferWolfowitzResult(
        weights=tuple(weights),
        log_det=math.log(det),
        leverages=tuple(leverages),
        max_leverage=q_max,
        dimension=d,
        duality_gap=q_max - float(d),
        iterations=iterations,
    )


def a_d_trace_chain_values(
    precision: Sequence[Sequence[float]],
) -> tuple[float, float, float]:
    """Return ``((tr(Lambda)/d)^(-1), (det Lambda)^(-1/d), tr(Lambda^(-1))/d)``."""
    d = len(precision)
    if d == 0 or any(len(row) != d for row in precision):
        raise ValueError("precision must be non-empty square")
    det, inv = _mat_det_and_inv_float(precision)
    if det <= 0.0:
        raise ValueError("precision must be positive definite")
    tr_p = sum(precision[i][i] for i in range(d))
    tr_inv = sum(inv[i][i] for i in range(d))
    lower = (tr_p / d) ** (-1.0)
    middle = det ** (-1.0 / d)
    upper = tr_inv / d
    return lower, middle, upper


def greedy_vs_optimal_gaussian_mi(
    prior_precision: Sequence[Sequence[Number]],
    candidates: Sequence[Sequence[Number]],
    k: int,
) -> tuple[tuple[int, ...], float, tuple[int, ...], float]:
    """Compare greedy sequential max-MI selection against brute-force optimal ``k``-subset.

    Uses exact rational arithmetic for precision updates and determinants.
    Returns ``(greedy_indices, greedy_mi, opt_indices, opt_mi)``.
    """
    m = len(candidates)
    if not (1 <= k <= m):
        raise ValueError("k must satisfy 1 <= k <= len(candidates)")
    det0, inv0 = mat_det_and_inv_exact(prior_precision)
    if det0 <= 0:
        raise ValueError("prior precision must have positive determinant")
    # Greedy selection using exact Sherman--Morrison updates
    cur_inv = inv0
    chosen: list[int] = []
    remaining = set(range(m))
    greedy_det_ratio = Fraction(1)
    for _ in range(k):
        best_i = max(
            remaining,
            key=lambda i: quad_form_exact(cur_inv, candidates[i], candidates[i]),
        )
        cur_inv, s = sherman_morrison_exact(cur_inv, candidates[best_i])
        greedy_det_ratio *= Fraction(1) + s
        chosen.append(best_i)
        remaining.remove(best_i)
    greedy_mi = 0.5 * math.log(float(greedy_det_ratio))

    # Brute-force optimal k-subset
    best_opt: tuple[int, ...] = tuple(range(k))
    best_det = Fraction(0)
    for subset in itertools.combinations(range(m), k):
        mat = [[_to_frac(x) for x in row] for row in prior_precision]
        for idx in subset:
            mat = mat_add_exact(mat, rank_one_exact(candidates[idx]))
        det_s, _ = mat_det_and_inv_exact(mat)
        if det_s > best_det:
            best_det = det_s
            best_opt = subset
    opt_mi = 0.5 * math.log(float(best_det / det0))
    return tuple(chosen), greedy_mi, best_opt, opt_mi
