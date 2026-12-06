"""Exact rational certificates for assay reliability attenuation and anytime-valid e-values.

Matches the Lean 4 formalization in ``Formal.Stats.Reliability``:
- Shrout-Fleiss ICC(1, k) Spearman-Brown prophecy formula, inversion, and diminishing returns
- Exact assay-noise R^2 attenuation ceiling R^2(Y_hat, Y_obs) = rho_Y * R^2(Y_hat, Y_true)
- Finite-filtration optional stopping (first-passage time, and arbitrary stopping times via
  exhaustive enumeration in ``solved.anytime_evalue``) and Ville's maximal inequality
- e-value convex-mixture merging, GRO Kelly optimality, and logarithmic mixture regret
- Peeking at k independent level-alpha stages: rejection probability 1 - (1 - alpha)^k
  (k = 2: alpha -> 2 alpha - alpha^2); plain arithmetic on independent stages
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def spearman_brown_exact(rho: Fraction, k: int) -> Fraction:
    """Exact rational Spearman-Brown reliability k * rho / (1 + (k - 1) * rho)."""
    if k < 1 or not (0 < rho < 1):
        raise ValueError("Need k >= 1 and 0 < rho < 1")
    return (k * rho) / (1 + (k - 1) * rho)


def min_replicates_for_icc(rho: Fraction, target: Fraction) -> int:
    """Exact minimum integer k >= 1 achieving Spearman-Brown ICC(1, k) >= target."""
    if not (0 < rho < 1) or not (0 < target < 1):
        raise ValueError("rho and target must lie in (0, 1)")
    threshold = (target * (1 - rho)) / (rho * (1 - target))
    # Ceiling of positive rational fraction
    num, den = threshold.numerator, threshold.denominator
    k = (num + den - 1) // den
    return max(1, k)


@dataclass(frozen=True)
class AttenuationReport:
    """Exact rational assay-noise R^2 attenuation and MSE floor summary."""

    var_true: Fraction
    var_eps: Fraction
    var_obs: Fraction
    reliability: Fraction
    r2_true: Fraction
    r2_obs: Fraction
    mse_true: Fraction
    mse_obs: Fraction


def assay_attenuation_exact(
    probs: list[Fraction],
    y_true: list[Fraction],
    eps: list[Fraction],
    y_hat: list[Fraction],
) -> AttenuationReport:
    """Compute exact rational R^2 attenuation and MSE decomposition on a finite probability space."""
    n = len(probs)
    if n == 0 or any(len(v) != n for v in (y_true, eps, y_hat)):
        raise ValueError("All vectors must be nonempty and equal length")
    if sum(probs) != 1 or any(p < 0 for p in probs):
        raise ValueError("probs must be nonnegative and sum to 1")

    def mean(x: list[Fraction]) -> Fraction:
        return sum(p * xi for p, xi in zip(probs, x, strict=True))

    def cov(x: list[Fraction], y: list[Fraction]) -> Fraction:
        mx, my = mean(x), mean(y)
        return sum(p * (xi - mx) * (yi - my) for p, xi, yi in zip(probs, x, y, strict=True))

    y_obs = [yt + e for yt, e in zip(y_true, eps, strict=True)]
    vt = cov(y_true, y_true)
    ve = cov(eps, eps)
    vo = cov(y_obs, y_obs)
    vh = cov(y_hat, y_hat)
    if vt <= 0 or vh <= 0:
        raise ValueError("Var(y_true) and Var(y_hat) must be strictly positive")
    rel = vt / (vt + ve)
    r2_t = cov(y_hat, y_true) ** 2 / (vh * vt)
    r2_o = cov(y_hat, y_obs) ** 2 / (vh * vo)
    mse_t = sum(p * (yh - yt) ** 2 for p, yh, yt in zip(probs, y_hat, y_true, strict=True))
    mse_o = sum(p * (yh - yo) ** 2 for p, yh, yo in zip(probs, y_hat, y_obs, strict=True))
    return AttenuationReport(
        var_true=vt,
        var_eps=ve,
        var_obs=vo,
        reliability=rel,
        r2_true=r2_t,
        r2_obs=r2_o,
        mse_true=mse_t,
        mse_obs=mse_o,
    )


def ville_stopped_check_exact(
    probs: list[Fraction],
    process: list[list[Fraction]],
    threshold: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (P(max_t M_t >= c), E[M_tau], E[M_0] / c) for a finite-horizon process."""
    if not probs or sum(probs) != 1 or any(p < 0 for p in probs):
        raise ValueError("probs must be nonnegative and sum to 1")
    if not process or any(len(row) != len(probs) for row in process) or threshold <= 0:
        raise ValueError("process rows must match probs length and threshold > 0")
    t_len = len(process)
    n = len(probs)
    hit_prob = Fraction(0)
    e_stopped = Fraction(0)
    for w in range(n):
        hit_t = None
        for t in range(t_len):
            if process[t][w] >= threshold:
                hit_t = t
                break
        if hit_t is not None:
            hit_prob += probs[w]
            e_stopped += probs[w] * process[hit_t][w]
        else:
            e_stopped += probs[w] * process[-1][w]
    e0 = sum(probs[w] * process[0][w] for w in range(n))
    return hit_prob, e_stopped, e0 / threshold


def evalue_mixture_growth(
    p: list[float],
    q: list[float],
    weights: list[float],
    e_values: list[list[float]],
) -> tuple[float, float, list[float]]:
    """Return (KL(Q||P), E_Q[ln E_mix], [E_Q[ln E_m] + ln w_m]) for positive e-values."""
    if not p or len(p) != len(q) or any(x <= 0.0 for x in p) or any(x <= 0.0 for x in q):
        raise ValueError("p and q must be strictly positive of equal length")
    if not weights or len(weights) != len(e_values) or abs(sum(weights) - 1.0) > 1e-12:
        raise ValueError("weights must match e_values and sum to 1")
    kl = sum(qx * math.log(qx / px) for qx, px in zip(q, p, strict=True))
    n = len(p)
    e_mix = [sum(w * ev[i] for w, ev in zip(weights, e_values, strict=True)) for i in range(n)]
    g_mix = sum(q[i] * math.log(e_mix[i]) for i in range(n))
    member_lb = [
        sum(q[i] * math.log(ev[i]) for i in range(n)) + math.log(w)
        for w, ev in zip(weights, e_values, strict=True)
    ]
    return kl, g_mix, member_lb


def peeking_type1_independent_stages(alpha: Fraction, stages: int) -> Fraction:
    """P(reject at some stage) = 1 - (1 - alpha)^stages for independent level-alpha stages.

    This is arithmetic on independent stages (Armitage-McPherson-Rowe 1969), not a statement
    about general sequential designs with dependent stages.
    """
    if not (0 < alpha < 1) or stages < 1:
        raise ValueError("need 0 < alpha < 1 and stages >= 1")
    return 1 - (1 - alpha) ** stages
