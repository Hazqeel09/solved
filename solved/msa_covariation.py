"""Exact rational and numerical oracles for MSA covariation and precision barriers."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def effective_depth(cluster_sizes: Sequence[Fraction]) -> Fraction:
    """Compute cluster-reweighted effective sample depth N_eff = sum(1 / m_i)."""
    if not cluster_sizes:
        raise ValueError("cluster_sizes must be nonempty")
    total = Fraction(0)
    for m in cluster_sizes:
        if m < 1:
            raise ValueError("each cluster size must satisfy m_i >= 1")
        total += Fraction(1, 1) / m
    return total


def partial_correlation_three_node(r12: float, r23: float, r13: float) -> float:
    """Compute partial correlation r_{13|2} for a 3-node correlation triple."""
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
    """Return asymptotic sample correlation variance (1 - r^2)^2 / N_eff."""
    if r * r >= 1:
        raise ValueError("correlation must satisfy r^2 < 1")
    if n_eff <= 0:
        raise ValueError("n_eff must be positive")
    one_minus_r2 = Fraction(1, 1) - r * r
    return (one_minus_r2 * one_minus_r2) / n_eff


def contact_ppv_ratio(
    true_contacts: Fraction, bg_fp: Fraction, trans_fp: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (ppv_direct, ppv_full, ppv_direct / ppv_full) for transitive contact contamination."""
    if true_contacts <= 0:
        raise ValueError("true_contacts must be positive")
    if bg_fp < 0 or trans_fp <= 0:
        raise ValueError("bg_fp >= 0 and trans_fp > 0 required")
    ppv_direct = true_contacts / (true_contacts + bg_fp)
    ppv_full = true_contacts / (true_contacts + bg_fp + trans_fp)
    return ppv_direct, ppv_full, ppv_direct / ppv_full
