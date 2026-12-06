"""Exact certificates and evaluators for Euclidean distance geometry and TM-score–RMSD envelopes.

Matches the Lean 4 formalization in ``Formal.Geometry.DistGeom``:
- Double-centered Gram reconstruction and trace identity; exact LDL realization (Schoenberg converse)
- Exact 3-point triangle-inequality violation minimum l2 and linf repair floors
- Regular-simplex dimension obstruction and average pairwise squared-distance ceiling
- Two-sided envelope between the TM-score of a fixed deviation profile and its RMSD
- Radius-of-gyration superposition RMSD lower floor
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def double_center_gram_exact(dist_sq: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact Schoenberg double-centering G_ij = -(1/2)(D_ij - D_i. - D_.j + D_..)."""
    n = len(dist_sq)
    if n == 0 or any(len(row) != n for row in dist_sq):
        raise ValueError("dist_sq must be a nonempty square matrix")
    row_means = [sum(row) / n for row in dist_sq]
    col_means = [sum(dist_sq[i][j] for i in range(n)) / n for j in range(n)]
    grand_mean = sum(row_means) / n
    return [
        [
            -Fraction(1, 2) * (dist_sq[i][j] - row_means[i] - col_means[j] + grand_mean)
            for j in range(n)
        ]
        for i in range(n)
    ]


@dataclass(frozen=True)
class TriangleRepairExact:
    """Exact 3-point triangle-inequality violation repair floors and optimal projection."""

    deficit: Fraction
    l2_sq_floor: Fraction
    linf_floor: Fraction
    repaired_triple: tuple[Fraction, Fraction, Fraction]


def triangle_repair_exact(d12: Fraction, d23: Fraction, d13: Fraction) -> TriangleRepairExact:
    """Compute exact minimum l2^2 and linf repair costs when d13 > d12 + d23."""
    deficit = d13 - d12 - d23
    if deficit <= 0:
        raise ValueError("triple does not violate d13 > d12 + d23")
    step = deficit / 3
    return TriangleRepairExact(
        deficit=deficit,
        l2_sq_floor=(deficit**2) / 3,
        linf_floor=step,
        repaired_triple=(d12 + step, d23 + step, d13 - step),
    )


@dataclass(frozen=True)
class TMRMSDEnvelopeExact:
    """Exact rational two-sided TM-score vs. RMSD envelope."""

    rmsd_sq: Fraction
    tm_score: Fraction
    lower_bound: Fraction
    upper_bound: Fraction


def tm_rmsd_envelope_exact(distances: list[Fraction], d0: Fraction) -> TMRMSDEnvelopeExact:
    """Compute exact rational TM-score, RMSD^2, and sharp two-sided TM-RMSD bounds."""
    if not distances:
        raise ValueError("distances must be nonempty")
    if d0 <= 0:
        raise ValueError("d0 must be strictly positive")
    if any(d < 0 for d in distances):
        raise ValueError("distances must be nonnegative")
    length = len(distances)
    rmsd_sq = sum(d**2 for d in distances) / length
    ubar = rmsd_sq / (d0**2)
    tm = sum(Fraction(1) / (1 + (d / d0) ** 2) for d in distances) / length
    lower = Fraction(1) / (1 + ubar)
    upper = 1 - Fraction(1, length) + Fraction(1) / (length * (1 + length * ubar))
    return TMRMSDEnvelopeExact(
        rmsd_sq=rmsd_sq,
        tm_score=tm,
        lower_bound=lower,
        upper_bound=upper,
    )


def rg_superposition_floor_float(
    weights: list[float], x_pts: list[tuple[float, ...]], y_pts: list[tuple[float, ...]]
) -> tuple[float, float, float]:
    """Compute (rg_x, rg_y, |rg_x - rg_y|) lower floor on any isometric superposition RMSD."""
    if not weights or len(weights) != len(x_pts) or len(weights) != len(y_pts):
        raise ValueError("weights, x_pts, and y_pts must be nonempty and equal length")
    if any(w < 0 for w in weights):
        raise ValueError("weights must be nonnegative")
    rg_x = math.sqrt(sum(w * sum(c * c for c in p) for w, p in zip(weights, x_pts, strict=True)))
    rg_y = math.sqrt(sum(w * sum(c * c for c in p) for w, p in zip(weights, y_pts, strict=True)))
    return rg_x, rg_y, abs(rg_x - rg_y)


def ldl_embedding_exact(
    dist_sq: list[list[Fraction]],
) -> tuple[list[Fraction], list[list[Fraction]]]:
    """Exact Schoenberg realization of a squared-distance matrix, or ValueError.

    ``dist_sq`` must be symmetric with zero diagonal. The double-centred matrix
    ``G = -(1/2) J D J`` is factored exactly as ``G = L diag(d) L^T`` (LDL^T with
    rational pivots). Returns ``(d, L)`` with every ``d_k >= 0``; the points
    ``x_i = (sqrt(d_k) L[i][k])_k`` then satisfy ``|x_i - x_j|^2 = D_ij``, i.e.
    ``D_ij = sum_k d_k (L[i][k] - L[j][k])^2``, which is checked exactly before returning.
    Raises ``ValueError`` when ``G`` is not positive semidefinite, which (Schoenberg 1935,
    Young-Householder 1938) is exactly when ``D`` is not a squared Euclidean distance matrix.
    """
    n = len(dist_sq)
    if n == 0 or any(len(row) != n for row in dist_sq):
        raise ValueError("dist_sq must be a nonempty square matrix")
    for i in range(n):
        if dist_sq[i][i] != 0:
            raise ValueError("diagonal must be zero")
        for j in range(n):
            if dist_sq[i][j] != dist_sq[j][i]:
                raise ValueError("matrix must be symmetric")
    a = [row[:] for row in double_center_gram_exact(dist_sq)]
    pivots: list[Fraction] = []
    lmat = [[Fraction(0)] * n for _ in range(n)]
    for k in range(n):
        piv = a[k][k]
        if piv < 0:
            raise ValueError("double-centred Gram matrix is not positive semidefinite")
        pivots.append(piv)
        if piv == 0:
            if any(a[i][k] != 0 for i in range(k, n)):
                raise ValueError("double-centred Gram matrix is not positive semidefinite")
            lmat[k][k] = Fraction(1)
            continue
        for i in range(k, n):
            lmat[i][k] = a[i][k] / piv
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] -= lmat[i][k] * a[k][j]
    for i in range(n):
        for j in range(n):
            if sum(pivots[k] * (lmat[i][k] - lmat[j][k]) ** 2 for k in range(n)) != dist_sq[i][j]:
                raise AssertionError("exact reconstruction failed")  # pragma: no cover
    return pivots, lmat
