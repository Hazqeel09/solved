"""Exact tools for MSA sequence reweighting and second-moment structure of a linear chain.

* ``cluster_sizes_from_sequences`` / ``effective_depth``: the DCA-style reweighting
  ``N_eff = sum_i 1/m_i`` where ``m_i`` counts the sequences within a Hamming-identity threshold
  of sequence ``i`` (itself included).
* ``chain_covariance``, ``precision_matrix``, ``partial_covariance``: exact (``Fraction``)
  computations for the linear Markov chain ``X1 -> X2 -> X3`` built from its structural
  equations, used to test the zero partial correlation without assuming it.
* ``schur_precision_2x2``, ``correlation_sampling_variance``, ``contact_ppv_ratio``: arithmetic
  on given formulas (the variance formula is the large-N asymptotic variance for bivariate
  normal data; the PPV model is an ad hoc counting model, not a literature model).
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def cluster_sizes_from_sequences(
    sequences: Sequence[Sequence[int]], identity_threshold: Fraction
) -> list[Fraction]:
    """Cluster sizes m_i = #{j : identity(i, j) >= threshold}, counting j = i (so m_i >= 1)."""
    if not sequences:
        raise ValueError("sequences must be nonempty")
    length = len(sequences[0])
    if length == 0 or any(len(s) != length for s in sequences):
        raise ValueError("sequences must be nonempty and of equal length")
    if not 0 < identity_threshold <= 1:
        raise ValueError("identity_threshold must lie in (0, 1]")
    sizes = []
    for s in sequences:
        count = 0
        for t in sequences:
            same = sum(1 for x, y in zip(s, t) if x == y)
            if Fraction(same, length) >= identity_threshold:
                count += 1
        sizes.append(Fraction(count))
    return sizes


def effective_depth(cluster_sizes: Sequence[Fraction]) -> Fraction:
    """Cluster-reweighted effective sample depth N_eff = sum(1 / m_i), each m_i >= 1."""
    if not cluster_sizes:
        raise ValueError("cluster_sizes must be nonempty")
    total = Fraction(0)
    for m in cluster_sizes:
        if m < 1:
            raise ValueError("each cluster size must satisfy m_i >= 1")
        total += Fraction(1, 1) / m
    return total


def chain_covariance(
    var1: Fraction, a: Fraction, noise2: Fraction, b: Fraction, noise3: Fraction
) -> list[list[Fraction]]:
    """Covariance of X1, X2 = a X1 + e2, X3 = b X2 + e3 with independent centered e2, e3.

    Built as ``L D L^T`` with ``L`` the exact solution of the structural equations
    (X = L (X1, e2, e3)), so no factorization of the correlation is assumed.
    """
    if var1 <= 0 or noise2 < 0 or noise3 < 0:
        raise ValueError("var1 > 0 and noise variances >= 0 required")
    lower = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [a, Fraction(1), Fraction(0)],
        [b * a, b, Fraction(1)],
    ]
    diag = [var1, noise2, noise3]
    return [
        [sum(lower[i][k] * diag[k] * lower[j][k] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]


def precision_matrix(cov: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact inverse of a square rational matrix by Gauss-Jordan elimination."""
    n = len(cov)
    if n == 0 or any(len(row) != n for row in cov):
        raise ValueError("cov must be a nonempty square matrix")
    aug = [
        list(map(Fraction, cov[i])) + [Fraction(int(i == j)) for j in range(n)] for i in range(n)
    ]
    for col in range(n):
        pivot = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if pivot is None:
            raise ValueError("matrix is singular")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = aug[col][col]
        aug[col] = [x / scale for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [x - factor * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def partial_covariance(cov: Sequence[Sequence[Fraction]], i: int, j: int, k: int) -> Fraction:
    """Cov(X_i, X_j | X_k) = cov_ij - cov_ik cov_kj / cov_kk (Gaussian / linear projection)."""
    if cov[k][k] <= 0:
        raise ValueError("conditioning variance must be positive")
    return cov[i][j] - cov[i][k] * cov[k][j] / cov[k][k]


def partial_correlation_three_node(r12: float, r23: float, r13: float) -> float:
    """Partial correlation r_{13|2} = (r13 - r12 r23) / sqrt((1 - r12^2)(1 - r23^2)).

    The standard formula; ``r13`` is an input, so this function alone says nothing about chains.
    """
    if not (-1.0 < r12 < 1.0 and -1.0 < r23 < 1.0):
        raise ValueError("r12 and r23 must lie in (-1, 1)")
    denom = math.sqrt((1.0 - r12 * r12) * (1.0 - r23 * r23))
    return (r13 - r12 * r23) / denom


def schur_precision_2x2(r: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact precision entries (theta_11, theta_12) for 2x2 correlation [[1, r], [r, 1]]."""
    if r * r >= 1:
        raise ValueError("correlation must satisfy r^2 < 1")
    det = Fraction(1, 1) - r * r
    return Fraction(1, 1) / det, -r / det


def correlation_sampling_variance(r: Fraction, n_eff: Fraction) -> Fraction:
    """Asymptotic variance (1 - r^2)^2 / N of the sample correlation (bivariate normal)."""
    if r * r >= 1:
        raise ValueError("correlation must satisfy r^2 < 1")
    if n_eff <= 0:
        raise ValueError("n_eff must be positive")
    one_minus_r2 = Fraction(1, 1) - r * r
    return (one_minus_r2 * one_minus_r2) / n_eff


def contact_ppv_ratio(
    true_contacts: Fraction, bg_fp: Fraction, trans_fp: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Ad hoc counting model: (ppv_direct, ppv_full, ppv_direct / ppv_full).

    ``true_contacts`` true positives, ``bg_fp`` background false positives, and ``trans_fp``
    additional transitive false positives in the predicted list.
    """
    if true_contacts <= 0:
        raise ValueError("true_contacts must be positive")
    if bg_fp < 0 or trans_fp <= 0:
        raise ValueError("bg_fp >= 0 and trans_fp > 0 required")
    ppv_direct = true_contacts / (true_contacts + bg_fp)
    ppv_full = true_contacts / (true_contacts + bg_fp + trans_fp)
    return ppv_direct, ppv_full, ppv_direct / ppv_full
