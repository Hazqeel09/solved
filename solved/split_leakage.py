"""Evaluators for split leakage, design effect, projection nulls, Lipschitz envelopes and ridge LOO.

Matches the Lean 4 module ``Formal.Stats.SplitLeakage``:
- the scaffold collision model and its size-weighted comparisons (Chebyshev, Jensen, floor)
- Kish design effect, derived from an equicorrelated covariance matrix
- McShane-Whitney envelopes for Lipschitz-consistent data
- the leave-one-out residual identity, checked against exact ridge/OLS refits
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


def collision_rate_by_enumeration(scaffold_sizes: list[int], train_fraction: Fraction) -> Fraction:
    """Probability that a random molecule has a training mate, by enumerating all assignments.

    Each molecule is placed in the training set independently with probability
    ``train_fraction``. Returns the average over molecules ``i`` of
    ``P(some other member of i's scaffold is in training | i is in the test set)``, computed by
    exhaustive enumeration of the 2^N assignments (independent of the closed form
    ``1 - (1 - f)^(m - 1)``).
    """
    if not scaffold_sizes or any(m < 1 for m in scaffold_sizes):
        raise ValueError("scaffold_sizes must be nonempty positive integers")
    if not (0 < train_fraction < 1):
        raise ValueError("train_fraction must lie strictly in (0, 1)")
    n_tot = sum(scaffold_sizes)
    if n_tot > 14:
        raise ValueError("enumeration limited to at most 14 molecules")
    scaffold_of = [g for g, m in enumerate(scaffold_sizes) for _ in range(m)]
    f = train_fraction
    hit = [Fraction(0)] * n_tot  # P(i in test and has a training mate)
    test = [Fraction(0)] * n_tot  # P(i in test)
    for mask in range(1 << n_tot):
        in_train = [(mask >> i) & 1 for i in range(n_tot)]
        weight = Fraction(1)
        for bit in in_train:
            weight *= f if bit else 1 - f
        for i in range(n_tot):
            if in_train[i]:
                continue
            test[i] += weight
            if any(
                in_train[j] and scaffold_of[j] == scaffold_of[i] for j in range(n_tot) if j != i
            ):
                hit[i] += weight
    return sum(h / t for h, t in zip(hit, test, strict=True)) / n_tot


def cluster_mean_variance_exact(
    n_clusters: int, cluster_size: int, sigma_sq: Fraction, rho: Fraction
) -> Fraction:
    """Variance of the mean of ``G m`` observations with equicorrelated clusters.

    Builds the full covariance matrix (``sigma_sq`` on the diagonal, ``rho * sigma_sq`` inside a
    cluster, 0 across clusters) and sums all entries divided by ``(G m)^2``.
    """
    if n_clusters < 1 or cluster_size < 1 or sigma_sq <= 0:
        raise ValueError("require positive sizes and variance")
    if not (-1 < rho <= 1):
        raise ValueError("rho must lie in (-1, 1]")
    n = n_clusters * cluster_size
    total = Fraction(0)
    for a in range(n):
        for b in range(n):
            if a == b:
                total += sigma_sq
            elif a // cluster_size == b // cluster_size:
                total += rho * sigma_sq
    return total / (n * n)


def _solve_exact(a: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Solve ``A x = b`` exactly by Gauss-Jordan elimination; raises ValueError if singular."""
    n = len(a)
    m = [row[:] + [bi] for row, bi in zip(a, b, strict=True)]
    for col in range(n):
        piv = next((r for r in range(col, n) if m[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular system")
        m[col], m[piv] = m[piv], m[col]
        pv = m[col][col]
        m[col] = [v / pv for v in m[col]]
        for r in range(n):
            if r != col and m[r][col] != 0:
                factor = m[r][col]
                m[r] = [v - factor * w for v, w in zip(m[r], m[col], strict=True)]
    return [m[r][n] for r in range(n)]


def ridge_fit_exact(
    x: list[list[Fraction]], y: list[Fraction], lam: Fraction, drop: int | None = None
) -> list[Fraction]:
    """Exact ridge (``lam > 0``) or OLS (``lam = 0``) coefficients, optionally leaving out row ``drop``.

    Solves ``(lam I + sum_j x_j x_j^T) beta = sum_j y_j x_j`` over the retained rows.
    """
    if not x or len(x) != len(y) or lam < 0:
        raise ValueError("require nonempty data of equal length and lam >= 0")
    p = len(x[0])
    rows = [j for j in range(len(x)) if j != drop]
    gram = [
        [(lam if a == b else Fraction(0)) + sum(x[j][a] * x[j][b] for j in rows) for b in range(p)]
        for a in range(p)
    ]
    rhs = [sum(y[j] * x[j][a] for j in rows) for a in range(p)]
    return _solve_exact(gram, rhs)


def ridge_leverages_exact(x: list[list[Fraction]], lam: Fraction) -> list[Fraction]:
    """Diagonal of the ridge hat matrix, ``h_i = x_i^T (lam I + X^T X)^{-1} x_i``."""
    if not x or lam < 0:
        raise ValueError("require nonempty data and lam >= 0")
    p = len(x[0])
    gram = [
        [(lam if a == b else Fraction(0)) + sum(row[a] * row[b] for row in x) for b in range(p)]
        for a in range(p)
    ]
    return [sum(xi[a] * s for a, s in enumerate(_solve_exact(gram, xi))) for xi in x]


def hat_matrix_exact(x: list[list[Fraction]]) -> list[list[Fraction]]:
    """Orthogonal projection ``X (X^T X)^{-1} X^T`` onto the column space of ``X`` (exact)."""
    if not x:
        raise ValueError("x must be nonempty")
    p = len(x[0])
    gram = [[sum(row[a] * row[b] for row in x) for b in range(p)] for a in range(p)]
    sols = [_solve_exact(gram, xi) for xi in x]  # (X^T X)^{-1} x_i
    return [[sum(xi[a] * sj[a] for a in range(p)) for sj in sols] for xi in x]
