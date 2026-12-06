"""Exact rational checks for online e-LOND FDR control (Xu-Ramdas 2024).

Trajectory simulation, exact FDR by enumeration of a finite probability space, and the
pathwise false-discovery-proportion bound.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class OnlineELondCertificate:
    """Exact rational online e-LOND FDR audit on a finite probability space."""

    horizon: int
    alpha: Fraction
    exact_fdr: Fraction
    null_discount_ceiling: Fraction


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def elond_trajectory_exact(
    e_stream: Sequence[int | Fraction],
    gammas: Sequence[int | Fraction],
    alpha: int | Fraction,
) -> list[bool]:
    """Simulate exact sequential e-LOND rejection trajectory for one realization."""
    if len(e_stream) != len(gammas) or not e_stream:
        raise ValueError("e_stream and gammas must be non-empty and of equal length")
    a_f = _as_fraction(alpha)
    if a_f <= 0:
        raise ValueError("alpha must be positive")
    gs = [_as_fraction(g) for g in gammas]
    es = [_as_fraction(e) for e in e_stream]
    if any(g < 0 for g in gs) or any(e < 0 for e in es):
        raise ValueError("gammas and e-values must be non-negative")
    if sum(gs, Fraction(0)) > 1:
        raise ValueError("discount sequence sum must be <= 1")
    decisions: list[bool] = []
    r_prev = 0
    for e_t, g_t in zip(es, gs):
        reject = a_f * g_t * (r_prev + 1) * e_t >= 1
        decisions.append(reject)
        if reject:
            r_prev += 1
    return decisions


def elond_fdr_certificate_exact(
    probs: Sequence[int | Fraction],
    e_matrix: Sequence[Sequence[int | Fraction]],
    gammas: Sequence[int | Fraction],
    null_indices: Sequence[int],
    alpha: int | Fraction,
) -> OnlineELondCertificate:
    """Verify null e-value conditions and compute exact online e-LOND FDR."""
    if not probs:
        raise ValueError("probs must be non-empty")
    ps = [_as_fraction(p) for p in probs]
    if any(p < 0 for p in ps) or sum(ps, Fraction(0)) != 1:
        raise ValueError("probs must be a valid probability distribution")
    t_len = len(e_matrix)
    if t_len == 0 or len(gammas) != t_len:
        raise ValueError("e_matrix and gammas must be non-empty with equal horizon")
    n_omega = len(ps)
    mat = [[_as_fraction(e) for e in row] for row in e_matrix]
    if any(len(row) != n_omega for row in mat):
        raise ValueError("each e-value row must match probability length")
    gs = [_as_fraction(g) for g in gammas]
    if any(g < 0 for g in gs) or sum(gs, Fraction(0)) > 1:
        raise ValueError("invalid discount weights")
    a_f = _as_fraction(alpha)
    if a_f <= 0:
        raise ValueError("alpha must be positive")
    null_set = set(null_indices)
    if any(t < 0 or t >= t_len for t in null_set):
        raise ValueError("null_indices out of range")
    for t in null_set:
        mean_t = sum((ps[w] * mat[t][w] for w in range(n_omega)), Fraction(0))
        if mean_t > 1:
            raise ValueError(f"null test {t} violates E[E_t] <= 1")
    fdr = Fraction(0)
    for w in range(n_omega):
        stream = [mat[t][w] for t in range(t_len)]
        rej = elond_trajectory_exact(stream, gs, a_f)
        total_r = sum(1 for r in rej if r)
        if total_r > 0:
            false_r = sum(1 for t, r in enumerate(rej) if r and t in null_set)
            fdr += ps[w] * Fraction(false_r, total_r)
    ceiling = a_f * sum((gs[t] for t in null_set), Fraction(0))
    return OnlineELondCertificate(
        horizon=t_len,
        alpha=a_f,
        exact_fdr=fdr,
        null_discount_ceiling=ceiling,
    )


def elond_fdp_exact(rejections: Sequence[bool], null_indices: Sequence[int]) -> Fraction:
    """False discovery proportion `|R cap H0| / max(|R|, 1)` of one realised rejection set."""
    t_len = len(rejections)
    nulls = set(null_indices)
    if any(t < 0 or t >= t_len for t in nulls):
        raise ValueError("null_indices out of range")
    total = sum(1 for r in rejections if r)
    false = sum(1 for t, r in enumerate(rejections) if r and t in nulls)
    return Fraction(false, max(total, 1))


def elond_pathwise_bound_exact(
    e_stream: Sequence[int | Fraction],
    gammas: Sequence[int | Fraction],
    alpha: int | Fraction,
    null_indices: Sequence[int],
) -> tuple[Fraction, Fraction]:
    """Return `(FDP, alpha * sum_{t in H0} gamma_t E_t)` for one realisation.

    The first entry never exceeds the second (pathwise e-LOND inequality, Xu-Ramdas 2024).
    """
    rej = elond_trajectory_exact(e_stream, gammas, alpha)
    gs = [_as_fraction(g) for g in gammas]
    es = [_as_fraction(e) for e in e_stream]
    a_f = _as_fraction(alpha)
    bound = a_f * sum((gs[t] * es[t] for t in set(null_indices)), Fraction(0))
    return elond_fdp_exact(rej, null_indices), bound
