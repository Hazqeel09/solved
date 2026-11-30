"""Exact rational certificates for ridge optimality, Sherman-Morrison, OBS, and capacity.

Covers ridge normal-equation global optimality, exact rank-one Sherman-Morrison
matrix inversion, spectral effective degrees of freedom, Optimal Brain Surgeon
single-weight pruning loss, and Eckart-Young-Mirsky Frobenius rank-capacity floors.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class ObsPruningCertificate:
    """Exact rational Optimal Brain Surgeon pruning step and quadratic loss increase."""

    pruned_index: int
    weight_value: Fraction
    hinv_diag: Fraction
    delta_weights: tuple[Fraction, ...]
    min_loss_increase: Fraction


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    return [
        [sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def _mat_vec(a: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((row[j] * x[j] for j in range(len(x))), Fraction(0)) for row in a]


def _dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def ridge_objective_exact(
    design_x: Sequence[Sequence[int | Fraction]],
    targets_y: Sequence[int | Fraction],
    weights: Sequence[int | Fraction],
    lam: int | Fraction,
) -> Fraction:
    """Return exact ridge objective `||Xw - y||_2^2 + lam * ||w||_2^2`."""
    if not design_x or not design_x[0]:
        raise ValueError("design matrix X must be non-empty")
    n, p = len(design_x), len(design_x[0])
    if len(targets_y) != n or len(weights) != p:
        raise ValueError("dimension mismatch between X, y, and w")
    lam_f = _as_fraction(lam)
    if lam_f < 0:
        raise ValueError("ridge penalty lam must be non-negative")
    x_mat = [[_as_fraction(v) for v in row] for row in design_x]
    y_vec = [_as_fraction(v) for v in targets_y]
    w_vec = [_as_fraction(v) for v in weights]
    preds = _mat_vec(x_mat, w_vec)
    data_loss = sum(((preds[i] - y_vec[i]) ** 2 for i in range(n)), Fraction(0))
    reg_loss = lam_f * sum((w * w for w in w_vec), Fraction(0))
    return data_loss + reg_loss


def sherman_morrison_update_exact(
    a_inv: Sequence[Sequence[int | Fraction]],
    u: Sequence[int | Fraction],
    v: Sequence[int | Fraction],
    scale: int | Fraction = 1,
) -> tuple[Fraction, list[list[Fraction]]]:
    """Return `(denom, (A + scale * u v^T)^{-1})` via exact rational Sherman-Morrison."""
    p = len(a_inv)
    if p == 0 or any(len(row) != p for row in a_inv):
        raise ValueError("a_inv must be a non-empty square matrix")
    if len(u) != p or len(v) != p:
        raise ValueError("vectors u and v must match matrix dimension")
    ainv = [[_as_fraction(x) for x in row] for row in a_inv]
    u_vec = [_as_fraction(x) for x in u]
    v_vec = [_as_fraction(x) for x in v]
    s = _as_fraction(scale)
    ainv_u = _mat_vec(ainv, u_vec)
    v_ainv = [sum((v_vec[i] * ainv[i][j] for i in range(p)), Fraction(0)) for j in range(p)]
    denom = 1 + s * _dot(v_vec, ainv_u)
    if denom == 0:
        raise ValueError("rank-one update is singular (denom == 0)")
    factor = s / denom
    b_inv = [[ainv[i][j] - factor * ainv_u[i] * v_ainv[j] for j in range(p)] for i in range(p)]
    return denom, b_inv


def effective_df_exact(gram_eigenvalues: Sequence[int | Fraction], lam: int | Fraction) -> Fraction:
    """Return exact spectral effective degrees of freedom `sum_j s2_j / (s2_j + lam)`."""
    lam_f = _as_fraction(lam)
    if lam_f <= 0:
        raise ValueError("lam must be positive")
    s2 = [_as_fraction(x) for x in gram_eigenvalues]
    if any(x < 0 for x in s2):
        raise ValueError("Gram eigenvalues must be non-negative")
    return sum((x / (x + lam_f) for x in s2), Fraction(0))


def obs_pruning_certificate_exact(
    h_inv: Sequence[Sequence[int | Fraction]],
    weights: Sequence[int | Fraction],
    prune_index: int,
) -> ObsPruningCertificate:
    """Compute exact Optimal Brain Surgeon single-weight pruning update and loss increase."""
    p = len(h_inv)
    if p == 0 or any(len(row) != p for row in h_inv):
        raise ValueError("h_inv must be a non-empty square matrix")
    if len(weights) != p:
        raise ValueError("weights length must match h_inv dimension")
    if prune_index < 0 or prune_index >= p:
        raise ValueError("prune_index out of range")
    hinv = [[_as_fraction(x) for x in row] for row in h_inv]
    w_vec = [_as_fraction(x) for x in weights]
    h_qq = hinv[prune_index][prune_index]
    if h_qq <= 0:
        raise ValueError("diagonal inverse Hessian entry must be positive")
    w_q = w_vec[prune_index]
    delta = tuple((-w_q / h_qq) * hinv[i][prune_index] for i in range(p))
    loss_inc = (w_q * w_q) / (2 * h_qq)
    return ObsPruningCertificate(
        pruned_index=prune_index,
        weight_value=w_q,
        hinv_diag=h_qq,
        delta_weights=delta,
        min_loss_increase=loss_inc,
    )


def rank_capacity_tail_floor_exact(
    singular_values: Sequence[int | Fraction], rank_limit: int
) -> Fraction:
    """Return exact Eckart-Young-Mirsky squared Frobenius residual floor `sum_{j >= r} sigma_j^2`."""
    if rank_limit < 0:
        raise ValueError("rank_limit must be non-negative")
    svs = sorted((_as_fraction(s) for s in singular_values), reverse=True)
    if any(s < 0 for s in svs):
        raise ValueError("singular values must be non-negative")
    return sum((s * s for s in svs[rank_limit:]), Fraction(0))
