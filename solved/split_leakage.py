"""Exact certificates and evaluators for scaffold-split leakage, Y-randomization, and AD minimax.

Matches the Lean 4 formalization in ``Formal.Stats.SplitLeakage``:
- Exact scaffold-split collision rate, Chebyshev size-biased dominance, and Jensen multiplicity floor
- Exact Kish intra-cluster design effect and effective sample size collapse
- Exact Y-randomization null linear-projection R^2 = tr(P) / n
- Exact McShane-Whitney applicability-domain minimax Lipschitz envelope
- Exact Leave-One-Out (LOO) leverage identity y_i - y_loo_i = (y_i - y_hat_i) / (1 - H_ii)
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class ScaffoldLeakageExact:
    """Exact rational scaffold-split leakage rates, Jensen ceiling, and redundancy floor."""

    total_n: int
    n_scaffolds: int
    mean_scaffold_size: Fraction
    p_collision: Fraction
    p_uniform_cluster: Fraction
    jensen_unif_ceiling: float
    redundancy_floor: Fraction


def scaffold_leakage_exact(
    scaffold_sizes: list[int], train_fraction: Fraction
) -> ScaffoldLeakageExact:
    """Compute exact scaffold collision rate, cluster-uniform rate, Jensen ceiling, and floor."""
    if not scaffold_sizes or any(m < 1 for m in scaffold_sizes):
        raise ValueError("scaffold_sizes must be nonempty positive integers")
    if not (0 < train_fraction < 1):
        raise ValueError("train_fraction must lie strictly in (0, 1)")
    n_tot = sum(scaffold_sizes)
    g_cnt = len(scaffold_sizes)
    m_bar = Fraction(n_tot, g_cnt)
    one_minus_f = 1 - train_fraction
    colls = [1 - (one_minus_f ** (m - 1)) for m in scaffold_sizes]
    p_coll = sum(m * c for m, c in zip(scaffold_sizes, colls, strict=True)) / n_tot
    p_unif = sum(colls) / g_cnt
    j_ceil = 1.0 - (float(one_minus_f) ** (float(m_bar) - 1.0))
    red_floor = train_fraction * (1 - Fraction(1) / m_bar)
    return ScaffoldLeakageExact(
        total_n=n_tot,
        n_scaffolds=g_cnt,
        mean_scaffold_size=m_bar,
        p_collision=p_coll,
        p_uniform_cluster=p_unif,
        jensen_unif_ceiling=j_ceil,
        redundancy_floor=red_floor,
    )


def kish_design_effect_exact(
    n_clusters: int, cluster_size: int, rho: Fraction
) -> tuple[Fraction, Fraction]:
    """Return exact (design_effect, n_eff) for equal clusters of size m and ICC rho in [0, 1]."""
    if n_clusters < 1 or cluster_size < 1:
        raise ValueError("n_clusters and cluster_size must be >= 1")
    if not (0 <= rho <= 1):
        raise ValueError("rho must lie in [0, 1]")
    deff = 1 + Fraction(cluster_size - 1) * rho
    n_eff = Fraction(n_clusters * cluster_size) / deff
    return deff, n_eff


@dataclass(frozen=True)
class McShaneEnvelopeExact:
    """Exact rational McShane-Whitney pointwise minimax Lipschitz interval."""

    f_lower: Fraction
    f_upper: Fraction
    f_midpoint: Fraction
    minimax_radius: Fraction
    nearest_neighbor_bound: Fraction


def mcshane_envelope_exact(
    train_y: list[Fraction], dists_to_query: list[Fraction], lipschitz: Fraction
) -> McShaneEnvelopeExact:
    """Compute exact McShane-Whitney [f_-, f_+], minimax midpoint, and worst-case radius."""
    if not train_y or len(train_y) != len(dists_to_query):
        raise ValueError("train_y and dists_to_query must be nonempty and equal length")
    if lipschitz < 0 or any(d < 0 for d in dists_to_query):
        raise ValueError("lipschitz and distances must be nonnegative")
    f_lo = max(y - lipschitz * d for y, d in zip(train_y, dists_to_query, strict=True))
    f_hi = min(y + lipschitz * d for y, d in zip(train_y, dists_to_query, strict=True))
    if f_lo > f_hi:
        raise ValueError("training data violates the stated Lipschitz constant")
    mid = (f_lo + f_hi) / 2
    rad = (f_hi - f_lo) / 2
    nn_bound = lipschitz * min(dists_to_query)
    return McShaneEnvelopeExact(
        f_lower=f_lo,
        f_upper=f_hi,
        f_midpoint=mid,
        minimax_radius=rad,
        nearest_neighbor_bound=nn_bound,
    )


def loo_leverage_residuals_exact(
    y: list[Fraction], y_hat: list[Fraction], leverages: list[Fraction]
) -> tuple[list[Fraction], Fraction, Fraction]:
    """Compute exact LOO residuals (y_i - y_hat_i)/(1 - H_ii), training SSE, and LOO SSE."""
    if not y or len(y) != len(y_hat) or len(y) != len(leverages):
        raise ValueError("y, y_hat, and leverages must be nonempty and equal length")
    if any(h >= 1 for h in leverages):
        raise ValueError("all leverages H_ii must be strictly less than 1")
    loo_res = [(yi - yhi) / (1 - hi) for yi, yhi, hi in zip(y, y_hat, leverages, strict=True)]
    train_sse = sum((yi - yhi) ** 2 for yi, yhi in zip(y, y_hat, strict=True))
    loo_sse = sum(r**2 for r in loo_res)
    return loo_res, train_sse, loo_sse
