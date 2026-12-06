"""Exact rational and numerical certificates for attention geometry barriers.

Covers local-window attention truncation TV and output error, softmax shift invariance
and LSE sandwich/Lipschitzness, Dobrushin attention rank-collapse contraction, linear
attention rank-d expressivity wall against identity retrieval, and multi-head dropping.
"""

from __future__ import annotations

import math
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


def window_truncation_certificate_exact(
    weights: Sequence[int | Fraction], window_indices: Sequence[int]
) -> tuple[Fraction, Fraction, list[Fraction]]:
    """Return `(out_of_window_mass, exact_l1_discrepancy, renormalized_weights)`."""
    if not weights:
        raise ValueError("weights must be non-empty")
    ps = [_as_fraction(w) for w in weights]
    if any(p < 0 for p in ps) or sum(ps, Fraction(0)) != 1:
        raise ValueError("weights must form a valid probability distribution")
    n = len(ps)
    w_set = set(window_indices)
    if any(j < 0 or j >= n for j in w_set):
        raise ValueError("window_indices out of range")
    eta = sum((ps[j] for j in range(n) if j not in w_set), Fraction(0))
    if eta >= 1:
        raise ValueError("out-of-window mass must be strictly less than 1")
    q = [ps[j] / (1 - eta) if j in w_set else Fraction(0) for j in range(n)]
    l1 = sum((abs(q[j] - ps[j]) for j in range(n)), Fraction(0))
    return eta, l1, q


def log_sum_exp_sandwich_numeric(logits: Sequence[float]) -> tuple[float, float, float]:
    """Return `(max_logit, log_sum_exp, max_logit + log(n))`."""
    if not logits:
        raise ValueError("logits must be non-empty")
    m = max(logits)
    lse = m + math.log(sum(math.exp(z - m) for z in logits))
    return m, lse, m + math.log(len(logits))


def dobrushin_contraction_coeff_exact(
    attn_matrix: Sequence[Sequence[int | Fraction]],
) -> Fraction:
    """Return exact Dobrushin contraction factor `max_{i1, i2} (1 - sum_j min(A_{i1,j}, A_{i2,j}))`."""
    if not attn_matrix or not attn_matrix[0]:
        raise ValueError("attention matrix must be non-empty")
    n = len(attn_matrix)
    mat = [[_as_fraction(x) for x in row] for row in attn_matrix]
    if any(len(row) != n for row in mat):
        raise ValueError("attention matrix must be square")
    for row in mat:
        if any(x < 0 for x in row) or sum(row, Fraction(0)) != 1:
            raise ValueError("each row must be a valid probability distribution")
    max_coeff = Fraction(0)
    for i1 in range(n):
        for i2 in range(n):
            overlap = sum((min(mat[i1][j], mat[i2][j]) for j in range(n)), Fraction(0))
            coeff = 1 - overlap
            if coeff > max_coeff:
                max_coeff = coeff
    return max_coeff


def linear_attention_identity_floor_exact(seq_len: int, feature_dim: int) -> Fraction:
    """Return exact Frobenius squared-error floor `max(0, N - d)` for rank-`d` approximation of `I_N`."""
    if seq_len < 1 or feature_dim < 0:
        raise ValueError("require seq_len >= 1 and feature_dim >= 0")
    return Fraction(max(0, seq_len - feature_dim))


def _validate_stochastic(mat: Sequence[Sequence[Fraction]]) -> None:
    n = len(mat)
    if n == 0 or any(len(row) != n for row in mat):
        raise ValueError("attention matrix must be non-empty and square")
    for row in mat:
        if any(x < 0 for x in row) or sum(row, Fraction(0)) != 1:
            raise ValueError("each row must be a valid probability distribution")


def dobrushin_overlap_exact(attn_matrix: Sequence[Sequence[int | Fraction]]) -> Fraction:
    """Return `min_{i1,i2} sum_j min(A_{i1 j}, A_{i2 j})` (one minus the Dobrushin coefficient)."""
    mat = [[_as_fraction(x) for x in row] for row in attn_matrix]
    _validate_stochastic(mat)
    n = len(mat)
    return min(
        sum((min(mat[i1][j], mat[i2][j]) for j in range(n)), Fraction(0))
        for i1 in range(n)
        for i2 in range(n)
    )


def apply_attention_exact(
    attn_matrix: Sequence[Sequence[int | Fraction]],
    values: Sequence[Sequence[int | Fraction]],
) -> list[list[Fraction]]:
    """Return `A V` for row-stochastic `A` (n x n) and vector-valued tokens `V` (n x k)."""
    mat = [[_as_fraction(x) for x in row] for row in attn_matrix]
    _validate_stochastic(mat)
    vals = [[_as_fraction(x) for x in row] for row in values]
    n = len(mat)
    if len(vals) != n or n == 0 or any(len(r) != len(vals[0]) for r in vals):
        raise ValueError("values must have one equal-length row per token")
    k = len(vals[0])
    return [
        [sum((mat[i][j] * vals[j][c] for j in range(n)), Fraction(0)) for c in range(k)]
        for i in range(n)
    ]


def token_diameter_exact(values: Sequence[Sequence[int | Fraction]]) -> Fraction:
    """Return the maximal pairwise l1 distance between token vectors (exact)."""
    vals = [[_as_fraction(x) for x in row] for row in values]
    if not vals or any(len(r) != len(vals[0]) for r in vals):
        raise ValueError("values must be a non-empty rectangular array")
    return max(sum((abs(a - b) for a, b in zip(u, v)), Fraction(0)) for u in vals for v in vals)


def iterated_collapse_certificate_exact(
    matrices: Sequence[Sequence[Sequence[int | Fraction]]],
    values: Sequence[Sequence[int | Fraction]],
) -> tuple[Fraction, Fraction]:
    """Return `(diameter_after_all_layers, product_bound)`.

    `product_bound = prod_t (1 - overlap(A_t)) * diameter(values)`; the Lean theorem
    `attention_dobrushin_iterated` says the first never exceeds the second.
    """
    v = [[_as_fraction(x) for x in row] for row in values]
    d0 = token_diameter_exact(v)
    bound = d0
    for a in matrices:
        bound *= 1 - dobrushin_overlap_exact(a)
        v = apply_attention_exact(a, v)
    return token_diameter_exact(v), bound


def matrix_product_exact(
    matrices: Sequence[Sequence[Sequence[int | Fraction]]],
) -> list[list[Fraction]]:
    """Return `A_{k-1} ... A_0` (the layer-by-layer product, first matrix applied first)."""
    if not matrices:
        raise ValueError("need at least one matrix")
    n = len(matrices[0])
    prod = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for a in matrices:
        af = [[_as_fraction(x) for x in row] for row in a]
        _validate_stochastic(af)
        if len(af) != n:
            raise ValueError("matrices must share one size")
        prod = [
            [sum((af[i][k] * prod[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
            for i in range(n)
        ]
    return prod


def identity_residual_exact(matrix: Sequence[Sequence[int | Fraction]]) -> Fraction:
    """Return `||I_N - M||_F^2` for a square rational matrix."""
    n = len(matrix)
    if n == 0 or any(len(r) != n for r in matrix):
        raise ValueError("matrix must be non-empty and square")
    return sum(
        (
            (Fraction(int(i == j)) - _as_fraction(matrix[i][j])) ** 2
            for i in range(n)
            for j in range(n)
        ),
        Fraction(0),
    )


def matrix_rank_exact(matrix: Sequence[Sequence[int | Fraction]]) -> int:
    """Exact rank over the rationals."""
    rows = [[_as_fraction(x) for x in r] for r in matrix]
    if not rows or any(len(r) != len(rows[0]) for r in rows):
        raise ValueError("matrix must be non-empty and rectangular")
    rank = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(len(rows)):
            if r != rank and rows[r][col] != 0:
                f = rows[r][col] / rows[rank][col]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return rank
