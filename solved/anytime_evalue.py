"""Exact rational certificates for e-values, e-BH FDR, test supermartingales, winner's curse.

Covers finite-space e-value Markov validity, FDR control of self-consistent e-testing
procedures (Wang-Ramdas 2022, Proposition 2) with the base e-BH procedure and an independent
brute-force oracle for it, Ville's maximal inequality and optional stopping for finite test
supermartingales (all stopping rules enumerated), the Arnold-Groeneveld selection ceiling
with its explicit extremal distribution, and the sub-Gaussian ceiling.
"""

from __future__ import annotations

import itertools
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


def ebh_rejected_set_bruteforce(
    e_values: Sequence[int | Fraction], alpha: int | Fraction
) -> list[int]:
    """Independent oracle for the base e-BH set (Wang-Ramdas 2022, Section 3 and Prop. 2).

    Enumerates every subset ``R`` of hypotheses and keeps the largest self-consistent one,
    i.e. with ``e_k >= K / (alpha * |R|)`` for every ``k in R``. The base e-BH set dominates
    every self-consistent set, so it is the unique self-consistent set of maximal size.
    """
    if not e_values:
        raise ValueError("e_values must be non-empty")
    alpha_f = _as_fraction(alpha)
    if alpha_f <= 0:
        raise ValueError("alpha must be positive")
    es = [_as_fraction(e) for e in e_values]
    k_total = len(es)
    for size in range(k_total, 0, -1):
        for subset in itertools.combinations(range(k_total), size):
            if all(es[k] * alpha_f * size >= k_total for k in subset):
                return list(subset)
    return []


def winners_curse_extremal(
    num_variables: int, peak: int | Fraction
) -> tuple[list[Fraction], list[list[Fraction]]]:
    """Extremal distribution attaining ``E[max_k Z_k] = sigma * sqrt(K - 1)``.

    On ``Omega = {0..K-1}`` with the uniform law, ``Z_k(omega) = peak`` if ``omega == k`` and
    ``-peak / (K - 1)`` otherwise (``peak = sigma * sqrt(K - 1) >= 0``). Each ``Z_k`` has mean 0
    and second moment ``peak^2 / (K - 1) = sigma^2`` for ``K >= 2``; ``max_k Z_k = peak``.
    For ``K = 1`` the only variable is ``Z_0 = 0``.
    """
    if num_variables < 1:
        raise ValueError("num_variables must be at least 1")
    a = _as_fraction(peak)
    if a < 0:
        raise ValueError("peak must be non-negative")
    k = num_variables
    probs = [Fraction(1, k)] * k
    if k == 1:
        return probs, [[Fraction(0)]]
    low = -a / (k - 1)
    return probs, [[a if w == i else low for w in range(k)] for i in range(k)]


def _prefix_classes(paths: Sequence[Sequence[Fraction]], t: int) -> dict[tuple, list[int]]:
    classes: dict[tuple, list[int]] = {}
    for idx, path in enumerate(paths):
        classes.setdefault(tuple(path[: t + 1]), []).append(idx)
    return classes


def _validate_paths(
    probs: Sequence[int | Fraction], paths: Sequence[Sequence[int | Fraction]]
) -> tuple[list[Fraction], list[list[Fraction]]]:
    ps = _validate_probs(probs)
    if len(paths) != len(ps) or not paths:
        raise ValueError("paths must match probs and be non-empty")
    mat = [[_as_fraction(v) for v in path] for path in paths]
    horizon = len(mat[0])
    if horizon < 1 or any(len(path) != horizon for path in mat):
        raise ValueError("all paths must have the same positive length")
    if any(v < 0 for path in mat for v in path):
        raise ValueError("test supermartingale must be non-negative")
    return ps, mat


def is_supermartingale_natural(
    probs: Sequence[int | Fraction], paths: Sequence[Sequence[int | Fraction]]
) -> bool:
    """Check the supermartingale inequality on each atom of the natural filtration.

    Atoms at time ``t`` are the classes of outcomes with equal prefix ``(M_0, ..., M_t)``.
    Atom-wise ``E[M_{t+1} 1_A] <= E[M_t 1_A]`` is equivalent to the inequality for all
    events measurable at time ``t``.
    """
    ps, mat = _validate_paths(probs, paths)
    for t in range(len(mat[0]) - 1):
        for members in _prefix_classes(mat, t).values():
            lhs = sum((ps[i] * mat[i][t + 1] for i in members), Fraction(0))
            rhs = sum((ps[i] * mat[i][t] for i in members), Fraction(0))
            if lhs > rhs:
                return False
    return True


def ville_and_stopping_audit(
    probs: Sequence[int | Fraction],
    paths: Sequence[Sequence[int | Fraction]],
    alpha: int | Fraction,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exhaustive audit of a finite test supermartingale.

    ``paths[w]`` is ``(M_0, ..., M_T)`` on outcome ``w``. Returns
    ``(P(max_t M_t >= 1/alpha), alpha * E[M_0], max_tau E[M_tau], max_tau P(M_tau >= 1/alpha))``
    where ``tau`` ranges over ALL stopping times of the natural filtration (every choice, for
    each prefix atom at times ``< T``, of stopping or continuing; stopping at ``T`` is forced).
    Ville's inequality says the first entry is at most the second; optional stopping says
    the third is at most ``E[M_0]``.
    """
    ps, mat = _validate_paths(probs, paths)
    alpha_f = _as_fraction(alpha)
    if alpha_f <= 0:
        raise ValueError("alpha must be positive")
    if not is_supermartingale_natural(ps, mat):
        raise ValueError("process is not a supermartingale for its natural filtration")
    horizon = len(mat[0]) - 1
    threshold = 1 / alpha_f
    ever = sum((ps[i] for i, path in enumerate(mat) if max(path) >= threshold), Fraction(0))
    e0 = sum((ps[i] * mat[i][0] for i in range(len(ps))), Fraction(0))
    atoms = [(t, prefix) for t in range(horizon) for prefix in _prefix_classes(mat, t)]
    if len(atoms) > 18:
        raise ValueError("too many atoms for exhaustive stopping-rule enumeration")
    best_e = Fraction(0)
    best_p = Fraction(0)
    for flags in itertools.product((False, True), repeat=len(atoms)):
        stop_at = {atom for atom, flag in zip(atoms, flags, strict=True) if flag}
        e_tau = Fraction(0)
        p_tau = Fraction(0)
        for i, path in enumerate(mat):
            tau = horizon
            for t in range(horizon):
                if (t, tuple(path[: t + 1])) in stop_at:
                    tau = t
                    break
            e_tau += ps[i] * path[tau]
            if path[tau] >= threshold:
                p_tau += ps[i]
        best_e = max(best_e, e_tau)
        best_p = max(best_p, p_tau)
    return ever, alpha_f * e0, best_e, best_p
