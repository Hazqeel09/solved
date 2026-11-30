"""Exact rational and numerical certificates for e-values, e-BH FDR, and winner's curse.

Covers finite-space e-value Markov validity, Wang-Ramdas e-BH exact FDR under
arbitrary dependence, discrete finite-horizon Ville maximal bounds, Arnold-Groeneveld
sharp distribution-free selection ceilings, and Pisier-Massart sub-Gaussian ceilings.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class EbhCertificate:
    """Exact rational e-BH false discovery rate audit on a finite probability space."""

    num_hypotheses: int
    num_nulls: int
    alpha: Fraction
    exact_fdr: Fraction
    theoretical_ceiling: Fraction


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def _validate_probs(probs: Sequence[int | Fraction]) -> list[Fraction]:
    if not probs:
        raise ValueError("probability vector must be non-empty")
    ps = [_as_fraction(p) for p in probs]
    if any(p < 0 for p in ps):
        raise ValueError("probabilities must be non-negative")
    if sum(ps, Fraction(0)) != 1:
        raise ValueError("probabilities must sum to 1")
    return ps


def ebh_rejected_set_exact(e_values: Sequence[int | Fraction], alpha: int | Fraction) -> list[int]:
    """Compute the exact Wang-Ramdas e-BH rejection set for one realization."""
    if not e_values:
        raise ValueError("e_values must be non-empty")
    alpha_f = _as_fraction(alpha)
    if alpha_f <= 0:
        raise ValueError("alpha must be positive")
    es = [_as_fraction(e) for e in e_values]
    if any(e < 0 for e in es):
        raise ValueError("e-values must be non-negative")
    k_total = len(es)
    order = sorted(range(k_total), key=lambda idx: es[idx], reverse=True)
    k_star = 0
    for rank, idx in enumerate(order, start=1):
        if es[idx] * alpha_f * rank >= k_total:
            k_star = rank
    return sorted(order[:k_star])


def ebh_fdr_certificate_exact(
    probs: Sequence[int | Fraction],
    e_matrix: Sequence[Sequence[int | Fraction]],
    null_indices: Sequence[int],
    alpha: int | Fraction,
) -> EbhCertificate:
    """Compute exact e-BH FDR across a finite probability space.

    `e_matrix[k][omega]` is the k-th e-value at outcome `omega`.
    """
    ps = _validate_probs(probs)
    n_omega = len(ps)
    if not e_matrix:
        raise ValueError("e_matrix must have at least one hypothesis")
    k_total = len(e_matrix)
    mat = [[_as_fraction(e) for e in row] for row in e_matrix]
    if any(len(row) != n_omega for row in mat):
        raise ValueError("each e-value vector must match probability length")
    if any(e < 0 for row in mat for e in row):
        raise ValueError("e-values must be non-negative")
    alpha_f = _as_fraction(alpha)
    if alpha_f <= 0:
        raise ValueError("alpha must be positive")
    null_set = set(null_indices)
    if any(k < 0 or k >= k_total for k in null_set):
        raise ValueError("null_indices out of range")
    for k in null_set:
        mean_k = sum((ps[w] * mat[k][w] for w in range(n_omega)), Fraction(0))
        if mean_k > 1:
            raise ValueError(f"null hypothesis {k} violates E[E_k] <= 1 (got {mean_k})")
    exact_fdr = Fraction(0)
    for w in range(n_omega):
        e_omega = [mat[k][w] for k in range(k_total)]
        rej = ebh_rejected_set_exact(e_omega, alpha_f)
        if rej:
            false_disc = sum(1 for k in rej if k in null_set)
            exact_fdr += ps[w] * Fraction(false_disc, len(rej))
    ceiling = alpha_f * Fraction(len(null_set), k_total)
    return EbhCertificate(
        num_hypotheses=k_total,
        num_nulls=len(null_set),
        alpha=alpha_f,
        exact_fdr=exact_fdr,
        theoretical_ceiling=ceiling,
    )


def ebonferroni_fwer_certificate_exact(
    probs: Sequence[int | Fraction],
    e_matrix: Sequence[Sequence[int | Fraction]],
    null_indices: Sequence[int],
    alpha: int | Fraction,
) -> tuple[Fraction, Fraction, bool]:
    """Compute exact e-Bonferroni FWER, ceiling `alpha * |H0| / K`, and verify
    that every e-Bonferroni rejection set is contained in the e-BH rejection set."""
    ps = _validate_probs(probs)
    n_omega = len(ps)
    if not e_matrix:
        raise ValueError("e_matrix must have at least one hypothesis")
    k_total = len(e_matrix)
    mat = [[_as_fraction(e) for e in row] for row in e_matrix]
    if any(len(row) != n_omega for row in mat):
        raise ValueError("each e-value vector must match probability length")
    if any(e < 0 for row in mat for e in row):
        raise ValueError("e-values must be non-negative")
    alpha_f = _as_fraction(alpha)
    if alpha_f <= 0:
        raise ValueError("alpha must be positive")
    null_set = set(null_indices)
    if any(k < 0 or k >= k_total for k in null_set):
        raise ValueError("null_indices out of range")
    for k in null_set:
        mean_k = sum((ps[w] * mat[k][w] for w in range(n_omega)), Fraction(0))
        if mean_k > 1:
            raise ValueError(f"null hypothesis {k} violates E[E_k] <= 1 (got {mean_k})")
    threshold = Fraction(k_total) / alpha_f
    fwer = Fraction(0)
    ebh_dominates = True
    for w in range(n_omega):
        bonf_rej = {k for k in range(k_total) if mat[k][w] >= threshold}
        if bonf_rej & null_set:
            fwer += ps[w]
        ebh_rej = set(ebh_rejected_set_exact([mat[k][w] for k in range(k_total)], alpha_f))
        if not bonf_rej.issubset(ebh_rej):
            ebh_dominates = False
    ceiling = alpha_f * Fraction(len(null_set), k_total)
    return fwer, ceiling, ebh_dominates


def arnold_groeneveld_selection_audit(
    probs: Sequence[int | Fraction],
    z_matrix: Sequence[Sequence[int | Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    """Verify zero-mean marginals and return `(expected_max, max_variance, squared_ceiling)`.

    Here `expected_max^2 <= squared_ceiling = (K - 1) * max_variance` (sharp!).
    """
    ps = _validate_probs(probs)
    n_omega = len(ps)
    if not z_matrix:
        raise ValueError("z_matrix must have at least one variable")
    k_total = len(z_matrix)
    mat = [[_as_fraction(z) for z in row] for row in z_matrix]
    if any(len(row) != n_omega for row in mat):
        raise ValueError("each variable vector must match probability length")
    max_var = Fraction(0)
    for k in range(k_total):
        mean_k = sum((ps[w] * mat[k][w] for w in range(n_omega)), Fraction(0))
        if mean_k != 0:
            raise ValueError(f"variable {k} must have zero mean, got {mean_k}")
        var_k = sum((ps[w] * mat[k][w] * mat[k][w] for w in range(n_omega)), Fraction(0))
        if var_k > max_var:
            max_var = var_k
    exp_max = sum(
        (ps[w] * max(mat[k][w] for k in range(k_total)) for w in range(n_omega)),
        Fraction(0),
    )
    return exp_max, max_var, Fraction(k_total - 1) * max_var


def subgaussian_selection_ceiling(num_candidates: int, sigma: float) -> float:
    """Return Pisier-Massart sub-Gaussian selection ceiling `sigma * sqrt(2 * ln K)`."""
    if num_candidates < 1:
        raise ValueError("num_candidates must be at least 1")
    if sigma < 0.0:
        raise ValueError("sigma must be non-negative")
    return sigma * math.sqrt(2.0 * math.log(num_candidates))
