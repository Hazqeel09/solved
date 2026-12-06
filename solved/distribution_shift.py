"""Exact rational and numerical certificates for distribution-shift barriers.

Implements the exact algebraic identities, optimal witnesses, and finite-space
oracles corresponding to ``results/distribution-shift-barriers`` and
``formal/Formal/Stats/DistributionShift.lean``:

- Exact TV oscillation risk-shift envelope and two-level attainment witness.
- Exact covariate-shift importance-weighted risk decomposition, variance
  explosion bounds, and Kish effective sample factor ``1 / (1 + chi^2(Q || P))``.
- Total-variation domain-adaptation bound (a triangle inequality; the genuine
  Ben-David d_{H delta H} bound is checked in the tests by exhaustive enumeration)
  and the concept-drift impossibility floor ``sum_x min(P_x, Q_x) |f_P(x) - f_Q(x)|`` with attainment witness.
- Optimal discrete ``0``-``1`` transport coupling ``pi*(x, y)`` attaining ``TV(P, Q)``.
- Exact multi-target Pythagorean risk decomposition and irreducible Bayes
  conflict floor ``C(pi, P, y)`` (including shared-marginal pairwise formula).
- Active target-domain anchoring ``P_lambda = (1 - lambda) P + lambda Q`` exact
  ``chi^2`` collapse and support-independent cap ``(1 - lambda) / lambda``.
- Clipped importance-weighting bias and variance bounds and the (heuristic, not
  formalized) clipping threshold ``M*(n) = (n (1 + chi^2)^2 / 8)^(1/3)``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

Number = Fraction | int


def _to_frac(value: Number) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


def _validate_pmf(
    p: Sequence[Number], name: str, strictly_positive: bool = False
) -> list[Fraction]:
    if not p:
        raise ValueError(f"{name} must be non-empty")
    pf = [_to_frac(x) for x in p]
    if strictly_positive:
        if any(x <= 0 for x in pf):
            raise ValueError(f"{name} must be strictly positive everywhere")
    else:
        if any(x < 0 for x in pf):
            raise ValueError(f"{name} must be non-negative")
    if sum(pf, Fraction(0)) != Fraction(1):
        raise ValueError(f"{name} must sum to 1")
    return pf


def fin_mean_exact(p: Sequence[Number], f: Sequence[Number]) -> Fraction:
    """Exact finite expectation ``E_p[f]``."""
    if len(p) != len(f):
        raise ValueError("length mismatch")
    return sum((_to_frac(px) * _to_frac(fx) for px, fx in zip(p, f, strict=True)), Fraction(0))


def fin_var_exact(p: Sequence[Number], f: Sequence[Number]) -> Fraction:
    """Exact finite variance ``Var_p(f)``."""
    mu = fin_mean_exact(p, f)
    return sum(
        (_to_frac(px) * (_to_frac(fx) - mu) ** 2 for px, fx in zip(p, f, strict=True)),
        Fraction(0),
    )


def fin_tv_exact(p: Sequence[Number], q: Sequence[Number]) -> Fraction:
    """Exact total variation distance ``(1/2) sum_x |p_x - q_x|``."""
    pf = _validate_pmf(p, "p")
    qf = _validate_pmf(q, "q")
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    return Fraction(1, 2) * sum((abs(px - qx) for px, qx in zip(pf, qf, strict=True)), Fraction(0))


def fin_chi2_exact(q: Sequence[Number], p: Sequence[Number]) -> Fraction:
    """Exact Pearson chi-squared divergence ``chi^2(q || p)``."""
    qf = _validate_pmf(q, "q")
    pf = _validate_pmf(p, "p")
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    total = Fraction(0)
    for qx, px in zip(qf, pf, strict=True):
        if px == 0:
            if qx != 0:
                raise ValueError("chi^2 is infinite: q(x) > 0 where p(x) = 0")
            continue
        total += px * (qx / px - Fraction(1)) ** 2
    return total


def fin_kl_float(q: Sequence[Number], p: Sequence[Number]) -> float:
    """Kullback--Leibler divergence ``KL(q || p)`` in nats."""
    qf = _validate_pmf(q, "q")
    pf = _validate_pmf(p, "p", strictly_positive=True)
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    total = 0.0
    for qx, px in zip(qf, pf, strict=True):
        if qx > 0:
            total += float(qx) * math.log(float(qx / px))
    return total


def tv_attainment_loss_exact(
    p: Sequence[Number],
    q: Sequence[Number],
    a: Number = Fraction(0),
    b: Number = Fraction(1),
) -> list[Fraction]:
    """Two-level witness ``l*(x) = b if p_x <= q_x else a`` attaining ``(b - a) TV(p, q)``."""
    pf = _validate_pmf(p, "p")
    qf = _validate_pmf(q, "q")
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    af, bf = _to_frac(a), _to_frac(b)
    if af > bf:
        raise ValueError("require a <= b")
    return [bf if px <= qx else af for px, qx in zip(pf, qf, strict=True)]


def optimal_discrete_coupling_exact(
    p: Sequence[Number],
    q: Sequence[Number],
) -> list[list[Fraction]]:
    """Explicit optimal ``0``-``1`` coupling ``pi*(x, y)`` with transport cost ``TV(p, q)``."""
    pf = _validate_pmf(p, "p")
    qf = _validate_pmf(q, "q")
    n = len(pf)
    if len(qf) != n:
        raise ValueError("p and q must have equal length")
    tv = fin_tv_exact(pf, qf)
    if tv == 0:
        return [[pf[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    pos = [max(pf[i] - qf[i], Fraction(0)) for i in range(n)]
    neg = [max(qf[j] - pf[j], Fraction(0)) for j in range(n)]
    return [
        [(min(pf[i], qf[i]) if i == j else Fraction(0)) + (pos[i] * neg[j]) / tv for j in range(n)]
        for i in range(n)
    ]


def concept_drift_floor_exact(
    p: Sequence[Number],
    q: Sequence[Number],
    f_p: Sequence[Number],
    f_q: Sequence[Number],
) -> tuple[Fraction, list[Fraction]]:
    """Exact concept-drift floor ``sum_x min(p_x, q_x) |f_p(x) - f_q(x)|`` and optimal ``h_opt``."""
    pf = _validate_pmf(p, "p")
    qf = _validate_pmf(q, "q")
    n = len(pf)
    if not (len(qf) == len(f_p) == len(f_q) == n):
        raise ValueError("all sequences must have equal length")
    fpf = [_to_frac(x) for x in f_p]
    fqf = [_to_frac(x) for x in f_q]
    floor = sum(
        (min(px, qx) * abs(yp - yq) for px, qx, yp, yq in zip(pf, qf, fpf, fqf, strict=True)),
        Fraction(0),
    )
    h_opt = [yp if qx <= px else yq for px, qx, yp, yq in zip(pf, qf, fpf, fqf, strict=True)]
    return floor, h_opt


@dataclass(frozen=True)
class MultiTargetConflictResult:
    """Exact decomposition for multi-target squared-loss risk."""

    pooled_marginal: tuple[Fraction, ...]
    consensus_target: tuple[Fraction, ...]
    irreducible_conflict: Fraction


def multi_target_conflict_exact(
    weights: Sequence[Number],
    distributions: Sequence[Sequence[Number]],
    targets: Sequence[Sequence[Number]],
) -> MultiTargetConflictResult:
    """Compute exact pooled marginal, consensus target ``y_bar``, and conflict ``C(pi, P, y)``."""
    pi = _validate_pmf(weights, "weights")
    s_count = len(pi)
    if len(distributions) != s_count or len(targets) != s_count:
        raise ValueError("weights, distributions, and targets must have equal outer length")
    p_list = [_validate_pmf(dist, f"P[{i}]") for i, dist in enumerate(distributions)]
    n = len(p_list[0])
    if any(len(dist) != n for dist in p_list):
        raise ValueError("all target distributions must have equal length")
    y_list = [[_to_frac(v) for v in row] for row in targets]
    if any(len(row) != n for row in y_list):
        raise ValueError("all target vectors must have equal length")

    pooled = [sum((pi[s] * p_list[s][x] for s in range(s_count)), Fraction(0)) for x in range(n)]
    consensus = [
        (
            sum((pi[s] * p_list[s][x] * y_list[s][x] for s in range(s_count)), Fraction(0))
            / pooled[x]
            if pooled[x] != 0
            else Fraction(0)
        )
        for x in range(n)
    ]
    conflict = sum(
        (
            pi[s]
            * sum(
                (p_list[s][x] * (y_list[s][x] - consensus[x]) ** 2 for x in range(n)),
                Fraction(0),
            )
            for s in range(s_count)
        ),
        Fraction(0),
    )
    return MultiTargetConflictResult(
        pooled_marginal=tuple(pooled),
        consensus_target=tuple(consensus),
        irreducible_conflict=conflict,
    )


def mix_dist_exact(
    p: Sequence[Number],
    q: Sequence[Number],
    lam: Number,
) -> list[Fraction]:
    """Anchored mixture source ``P_lambda = (1 - lambda) P + lambda Q``."""
    pf = _validate_pmf(p, "p")
    qf = _validate_pmf(q, "q")
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    lf = _to_frac(lam)
    if not (Fraction(0) <= lf <= Fraction(1)):
        raise ValueError("lambda must lie in [0, 1]")
    return [(Fraction(1) - lf) * px + lf * qx for px, qx in zip(pf, qf, strict=True)]


def active_anchoring_chi2_exact(
    p: Sequence[Number],
    q: Sequence[Number],
    lam: Number,
) -> tuple[Fraction, Fraction]:
    """Return ``(chi^2(Q || P_lambda), (1 - lambda) / lambda)`` for ``lambda in (0, 1]``."""
    lf = _to_frac(lam)
    if not (Fraction(0) < lf <= Fraction(1)):
        raise ValueError("lambda must lie in (0, 1]")
    p_lam = mix_dist_exact(p, q, lf)
    return fin_chi2_exact(q, p_lam), (Fraction(1) - lf) / lf


@dataclass(frozen=True)
class ClippedIWResult:
    """Exact bias, bias ceiling, variance, and variance ceiling for clipped IW."""

    true_risk: Fraction
    clipped_mean: Fraction
    bias: Fraction
    bias_upper_bound: Fraction
    clipped_variance: Fraction
    clipped_second_moment: Fraction
    second_moment_upper_bound: Fraction


def clipped_iw_exact(
    p: Sequence[Number],
    q: Sequence[Number],
    loss: Sequence[Number],
    bound_b: Number,
    clip_m: Number,
) -> ClippedIWResult:
    """Exact clipped importance-weighting bias-variance audit."""
    pf = _validate_pmf(p, "p", strictly_positive=True)
    qf = _validate_pmf(q, "q")
    if not (len(pf) == len(qf) == len(loss)):
        raise ValueError("p, q, and loss must have equal length")
    lf = [_to_frac(x) for x in loss]
    bf = _to_frac(bound_b)
    mf = _to_frac(clip_m)
    if mf <= 0:
        raise ValueError("clipping threshold M must be > 0")
    if any(x < 0 or x > bf for x in lf):
        raise ValueError("loss must satisfy 0 <= l(x) <= B")

    w_clipped = [min(qx / px, mf) for px, qx in zip(pf, qf, strict=True)]
    wl = [wx * lx for wx, lx in zip(w_clipped, lf, strict=True)]
    true_risk = fin_mean_exact(qf, lf)
    clipped_mean = fin_mean_exact(pf, wl)
    bias = true_risk - clipped_mean
    chi2 = fin_chi2_exact(qf, pf)
    bias_ub = (bf / (Fraction(4) * mf)) * (Fraction(1) + chi2)
    clipped_var = fin_var_exact(pf, wl)
    clipped_sec = fin_mean_exact(pf, [v * v for v in wl])
    sec_ub = bf * bf * mf
    return ClippedIWResult(
        true_risk=true_risk,
        clipped_mean=clipped_mean,
        bias=bias,
        bias_upper_bound=bias_ub,
        clipped_variance=clipped_var,
        clipped_second_moment=clipped_sec,
        second_moment_upper_bound=sec_ub,
    )


def optimal_clipped_iw_threshold(chi2: float, n_samples: int) -> tuple[float, float]:
    """Return optimal clipping threshold ``M*`` and normalized MSE ceiling ``MSE / B^2``.

    Minimizes ``(1 + chi^2)^2 / (16 M^2) + M / n`` over ``M > 0``, yielding
    ``M* = (n (1 + chi^2)^2 / 8)^(1/3)`` and ``MSE* / B^2 = (3/4) ((1 + chi^2) / n)^(2/3)``.
    """
    if chi2 < 0.0:
        raise ValueError("chi2 must be >= 0")
    if n_samples < 1:
        raise ValueError("n_samples must be >= 1")
    m_star = (n_samples * (1.0 + chi2) ** 2 / 8.0) ** (1.0 / 3.0)
    mse_norm = ((1.0 + chi2) ** 2) / (16.0 * m_star * m_star) + m_star / n_samples
    return m_star, mse_norm
