"""Exact certificates and evaluators for probabilistic consensus scoring and log-odds pooling.

Matches the Lean 4 formalization in ``Formal.Stats.Consensus``:
- Brier score strict propriety and exact Krogh-Vedelsby ambiguity decomposition
- Logarithmic (log-odds) pooling exact Chernoff ambiguity decomposition and forward-KL centroid
- Exact linear-pool vs. log-pool comparison gap KL(Q||P_lin) - KL(Q||P_log) = C_w - E_Q[delta]
  and Jeffreys disagreement symmetry
- Linear-pool Jensen-Shannon centroid optimality (unique reverse-KL centroid) and the
  weight-entropy ceiling JSD_w <= H(w) (a supremum approached, not attained, for positive P_m)
- Exact Bayes prior-shift log-odds recalibration and strict ranking invariance
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def expected_brier_exact(q: list[Fraction], r: list[Fraction]) -> Fraction:
    """Exact rational expected Brier score sum_x Q(x)(1 - 2 R(x)) + sum_x R(x)^2."""
    if not q or len(q) != len(r):
        raise ValueError("q and r must be nonempty and equal length")
    return sum(qx * (1 - 2 * rx) for qx, rx in zip(q, r, strict=True)) + sum(rx**2 for rx in r)


def brier_ambiguity_exact(
    q: list[Fraction],
    weights: list[Fraction],
    predictors: list[list[Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (B(Q, P_lin), avg_member_Brier, ambiguity_bonus)."""
    if not weights or len(weights) != len(predictors) or sum(weights) != 1:
        raise ValueError("weights must match predictors and sum to 1")
    k = len(q)
    if k == 0 or any(len(p) != k for p in predictors):
        raise ValueError("All predictors must match length of q")
    p_lin = [sum(w * p[x] for w, p in zip(weights, predictors, strict=True)) for x in range(k)]
    b_lin = expected_brier_exact(q, p_lin)
    b_avg = sum(w * expected_brier_exact(q, p) for w, p in zip(weights, predictors, strict=True))
    amb = sum(
        w * sum((p[x] - p_lin[x]) ** 2 for x in range(k))
        for w, p in zip(weights, predictors, strict=True)
    )
    return b_lin, b_avg, amb


def _kl(p: list[float], q: list[float]) -> float:
    return sum(px * math.log(px / qx) for px, qx in zip(p, q, strict=True) if px > 0.0)


@dataclass(frozen=True)
class PoolComparisonReport:
    """Complete information-geometric comparison of linear vs. logarithmic opinion pools."""

    p_lin: list[float]
    p_log: list[float]
    chernoff_affinity: float
    chernoff_disagree: float
    jsd_w: float
    weight_entropy: float
    kl_q_lin: float
    kl_q_log: float
    avg_kl_q_members: float
    e_q_delta: float
    e_lin_delta: float
    e_log_delta: float
    jeffreys_lin_log: float


def compare_opinion_pools(
    q: list[float],
    weights: list[float],
    predictors: list[list[float]],
) -> PoolComparisonReport:
    """Evaluate linear and logarithmic pools, Chernoff ambiguity, JSD, and Jeffreys symmetry."""
    if not weights or len(weights) != len(predictors):
        raise ValueError("weights and predictors must be nonempty and equal length")
    if any(w <= 0.0 for w in weights) or abs(sum(weights) - 1.0) > 1e-12:
        raise ValueError("weights must be strictly positive and sum to 1")
    k = len(q)
    if k == 0 or any(len(p) != k for p in predictors):
        raise ValueError("All predictors must match length of q")
    if any(qx < 0.0 for qx in q) or abs(sum(q) - 1.0) > 1e-12:
        raise ValueError("q must be nonnegative and sum to 1")
    for p in predictors:
        if any(px <= 0.0 for px in p) or abs(sum(p) - 1.0) > 1e-12:
            raise ValueError("All predictors must be strictly positive and sum to 1")

    p_lin = [sum(w * p[x] for w, p in zip(weights, predictors, strict=True)) for x in range(k)]
    g_unnorm = [
        math.prod(p[x] ** w for w, p in zip(weights, predictors, strict=True)) for x in range(k)
    ]
    z_w = sum(g_unnorm)
    c_w = -math.log(z_w)
    p_log = [g / z_w for g in g_unnorm]
    deltas = [math.log(pl / g) for pl, g in zip(p_lin, g_unnorm, strict=True)]

    jsd = sum(w * _kl(p, p_lin) for w, p in zip(weights, predictors, strict=True))
    h_w = -sum(w * math.log(w) for w in weights)
    kl_q_lin = _kl(q, p_lin)
    kl_q_log = _kl(q, p_log)
    avg_kl = sum(w * _kl(q, p) for w, p in zip(weights, predictors, strict=True))
    e_q_d = sum(qx * d for qx, d in zip(q, deltas, strict=True))
    e_lin_d = sum(px * d for px, d in zip(p_lin, deltas, strict=True))
    e_log_d = sum(px * d for px, d in zip(p_log, deltas, strict=True))
    jeffreys = _kl(p_log, p_lin) + _kl(p_lin, p_log)

    return PoolComparisonReport(
        p_lin=p_lin,
        p_log=p_log,
        chernoff_affinity=z_w,
        chernoff_disagree=c_w,
        jsd_w=jsd,
        weight_entropy=h_w,
        kl_q_lin=kl_q_lin,
        kl_q_log=kl_q_log,
        avg_kl_q_members=avg_kl,
        e_q_delta=e_q_d,
        e_lin_delta=e_lin_d,
        e_log_delta=e_log_d,
        jeffreys_lin_log=jeffreys,
    )


def bayes_prior_shift_recalibrate(p0: float, pi0: float, pi1: float) -> float:
    """Recalibrate binary posterior p0 from source prior pi0 to target prior pi1 via log-odds shift."""
    if not (0.0 < p0 < 1.0) or not (0.0 < pi0 < 1.0) or not (0.0 < pi1 < 1.0):
        raise ValueError("p0, pi0, and pi1 must lie in (0, 1)")
    logit0 = math.log(p0 / (1.0 - p0))
    shift = math.log((pi1 * (1.0 - pi0)) / (pi0 * (1.0 - pi1)))
    logit1 = logit0 + shift
    return 1.0 / (1.0 + math.exp(-logit1))


def bayes_prior_shift_exact(p0: Fraction, pi0: Fraction, pi1: Fraction) -> Fraction:
    """Exact rational prior-shift recalibration: posterior odds are multiplied by the prior-odds ratio.

    ``odds(p1) = odds(p0) * [pi1 / (1 - pi1)] / [pi0 / (1 - pi0)]`` (Saerens et al. 2002),
    equivalently ``logit(p1) = logit(p0) + ln(pi1 (1 - pi0) / (pi0 (1 - pi1)))``.
    """
    if not (0 < p0 < 1 and 0 < pi0 < 1 and 0 < pi1 < 1):
        raise ValueError("p0, pi0, and pi1 must lie in (0, 1)")
    odds = p0 / (1 - p0) * (pi1 / (1 - pi1)) / (pi0 / (1 - pi0))
    return odds / (1 + odds)
