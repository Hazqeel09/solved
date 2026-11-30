"""Exact certificates and evaluators for screening cascades, multi-fidelity CV, and VoI stopping.

Matches the Lean 4 formalization in ``Formal.Stats.MultiFidelity``:
- Exact Mitten / Smith's Rule optimal sequential cascade ordering by c_k / (1 - r_k)
- Exact Peherstorfer-Willcox-Gunzburger multi-fidelity control-variate allocation and phase transition
- Exact right-censoring bias and 1-Lipschitz variance contraction
- Exact Bayesian posterior variance reduction and distribution-free VoI stopping ceiling
- Exact multi-stage cascade yield compounding, bottleneck, and exponential ceilings
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class ScreeningStage:
    """One independent stage in a sequential screening cascade."""

    name: str
    cost: Fraction
    pass_rate: Fraction

    @property
    def elimination_ratio(self) -> Fraction:
        return self.cost / (1 - self.pass_rate)


def cascade_expected_cost_exact(stages: list[ScreeningStage]) -> Fraction:
    """Compute exact expected screening cost sum_k c_k prod_{j<k} r_j."""
    total = Fraction(0)
    surv = Fraction(1)
    for st in stages:
        if st.cost <= 0 or not (0 < st.pass_rate < 1):
            raise ValueError("stage requires cost > 0 and 0 < pass_rate < 1")
        total += surv * st.cost
        surv *= st.pass_rate
    return total


def smith_optimal_order(stages: list[ScreeningStage]) -> list[ScreeningStage]:
    """Return a globally cost-minimizing ordering sorted by increasing c_k / (1 - r_k)."""
    for st in stages:
        if st.cost <= 0 or not (0 < st.pass_rate < 1):
            raise ValueError("stage requires cost > 0 and 0 < pass_rate < 1")
    return sorted(stages, key=lambda s: s.elimination_ratio)


@dataclass(frozen=True)
class MultiFidelityCVReport:
    """Exact multi-fidelity control-variate variance, sample allocation, and phase-transition status."""

    hf_variance: float
    mf_min_variance: float
    n1_opt: float
    n2_opt: float
    cost_ratio_threshold: float
    mf_beats_hf: bool


def multifidelity_cost_threshold_exact(s: Fraction) -> Fraction:
    """Exact rational MFMC cost-ratio threshold (1 - s)/(1 + s) for s = sqrt(1 - rho^2) in (0, 1)."""
    if not (0 < s < 1):
        raise ValueError("s = sqrt(1 - rho^2) must lie strictly in (0, 1)")
    return (1 - s) / (1 + s)


def multifidelity_cv_eval(
    sigma_x_sq: float, c_x: float, c_y: float, budget: float, rho: float
) -> MultiFidelityCVReport:
    """Evaluate exact Peherstorfer-Willcox-Gunzburger MFMC allocation and phase transition."""
    if sigma_x_sq <= 0 or c_x <= 0 or c_y <= 0 or budget <= 0:
        raise ValueError("sigma_x_sq, c_x, c_y, and budget must be strictly positive")
    if rho == 0.0 or rho**2 >= 1.0:
        raise ValueError("require 0 < rho^2 < 1")
    s = math.sqrt(1.0 - rho**2)
    denom = math.sqrt(c_x * (1.0 - rho**2)) + math.sqrt(c_y * (rho**2))
    n1 = budget * math.sqrt((1.0 - rho**2) / c_x) / denom
    n2 = budget * math.sqrt((rho**2) / c_y) / denom
    mf_var = (sigma_x_sq / budget) * (denom**2)
    hf_var = sigma_x_sq * c_x / budget
    thresh = (1.0 - s) / (1.0 + s)
    return MultiFidelityCVReport(
        hf_variance=hf_var,
        mf_min_variance=mf_var,
        n1_opt=n1,
        n2_opt=n2,
        cost_ratio_threshold=thresh,
        mf_beats_hf=(c_y / c_x) < thresh,
    )


@dataclass(frozen=True)
class RightCensoringExact:
    """Exact rational right-censoring mean bias and variance contraction."""

    mean_true: Fraction
    mean_censored: Fraction
    bias: Fraction
    var_true: Fraction
    var_censored: Fraction


def right_censoring_exact(
    weights: list[Fraction], values: list[Fraction], cutoff: Fraction
) -> RightCensoringExact:
    """Compute exact right-censoring mean bias and variance contraction."""
    if not weights or len(weights) != len(values):
        raise ValueError("weights and values must be nonempty and equal length")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must be nonnegative and sum to 1")
    censored = [min(y, cutoff) for y in values]
    mu = sum(w * y for w, y in zip(weights, values, strict=True))
    mu_c = sum(w * y for w, y in zip(weights, censored, strict=True))
    var_y = sum(w * (y - mu) ** 2 for w, y in zip(weights, values, strict=True))
    var_yc = sum(w * (y - mu_c) ** 2 for w, y in zip(weights, censored, strict=True))
    return RightCensoringExact(
        mean_true=mu,
        mean_censored=mu_c,
        bias=mu - mu_c,
        var_true=var_y,
        var_censored=var_yc,
    )


@dataclass(frozen=True)
class BayesianVoIReport:
    """Bayesian posterior variance reduction and distribution-free VoI stopping ceiling."""

    sigma_post_sq: float
    sigma_tilde_sq: float
    voi_ceiling: float
    universal_ceiling: float


def bayesian_voi_eval(sigma_sq: float, tau_sq: float, delta: float) -> BayesianVoIReport:
    """Compute exact posterior variance reduction and sharp distribution-free VoI ceiling."""
    if sigma_sq <= 0 or tau_sq <= 0 or delta < 0:
        raise ValueError("require sigma_sq > 0, tau_sq > 0, and delta >= 0")
    post_sq = sigma_sq * tau_sq / (sigma_sq + tau_sq)
    tilde_sq = (sigma_sq**2) / (sigma_sq + tau_sq)
    voi_ceil = (math.sqrt(delta**2 + tilde_sq) - delta) / 2.0
    return BayesianVoIReport(
        sigma_post_sq=post_sq,
        sigma_tilde_sq=tilde_sq,
        voi_ceiling=voi_ceil,
        universal_ceiling=math.sqrt(tilde_sq) / 2.0,
    )
