"""Evaluators for screening cascades, two-model control variates, censoring and the Scarf bound.

Matches the Lean 4 module ``Formal.Stats.MultiFidelity``:
- cost-ratio ordering c_k / (1 - r_k) of independent sequential filters (Mitten 1960)
- two-model multi-fidelity control-variate allocation (Peherstorfer, Willcox and Gunzburger 2016),
  with and without the estimator constraint n2 >= n1
- right-censoring bias and variance contraction (elementary)
- the distribution-free bound of Scarf (1958) and Lo (1987) with the Normal-Normal variance
  reduction sigma^4 / (sigma^2 + tau^2)
- cascade yield compounding (elementary)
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
    """Compute posterior variance reduction and the distribution-free Scarf VoI ceiling."""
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


def mfmc_estimator_variance_exact(
    var_x: Fraction, var_y: Fraction, cov_xy: Fraction, n1: int, n2: int
) -> Fraction:
    """Exact variance of the two-model control-variate estimator, from first principles.

    The estimator is ``mean_{i<=n1} X_i - a (mean_{i<=n1} Y_i - mean_{i<=n2} Y_i)`` with
    ``a = cov_xy / var_y`` and ``n2 >= n1`` iid pairs ``(X_i, Y_i)`` (only the first ``n1``
    pairs use ``X``). It is expanded as ``sum_i (u_i X_i + v_i Y_i)`` and its variance is
    ``sum_i (u_i^2 var_x + 2 u_i v_i cov_xy + v_i^2 var_y)``. This equals
    ``var_x * ((1 - rho^2) / n1 + rho^2 / n2)`` with ``rho^2 = cov_xy^2 / (var_x var_y)``
    (Peherstorfer, Willcox and Gunzburger 2016).
    """
    if not (1 <= n1 <= n2):
        raise ValueError("require 1 <= n1 <= n2")
    if var_x <= 0 or var_y <= 0 or cov_xy**2 > var_x * var_y:
        raise ValueError("require positive variances and |corr| <= 1")
    a = cov_xy / var_y
    total = Fraction(0)
    for i in range(n2):
        u = Fraction(1, n1) if i < n1 else Fraction(0)
        v = Fraction(0)
        if i < n1:
            v -= a / n1
        v += a / n2
        total += u * u * var_x + 2 * u * v * cov_xy + v * v * var_y
    return total


@dataclass(frozen=True)
class ConstrainedMFMCReport:
    """Optimum of the MFMC variance over allocations with ``n2 >= n1`` (float, not a certificate)."""

    n1: float
    n2: float
    variance: float
    hf_variance: float
    unconstrained_feasible: bool
    beats_hf: bool


def multifidelity_constrained_eval(
    sigma_x_sq: float, c_x: float, c_y: float, budget: float, rho: float
) -> ConstrainedMFMCReport:
    """Minimize ``sigma^2((1-rho^2)/n1 + rho^2/n2)`` subject to ``n1 c_x + n2 c_y = B`` and ``n2 >= n1``.

    The variance is convex in ``n1`` along the budget line, so if the unconstrained optimum has
    ``n2 < n1`` the constrained optimum is the boundary ``n1 = n2 = B / (c_x + c_y)``.
    Floating-point evaluation; use it for sanity checks, not as a certificate.
    """
    if sigma_x_sq <= 0 or c_x <= 0 or c_y <= 0 or budget <= 0:
        raise ValueError("sigma_x_sq, c_x, c_y, and budget must be strictly positive")
    if rho == 0.0 or rho**2 >= 1.0:
        raise ValueError("require 0 < rho^2 < 1")
    unc = multifidelity_cv_eval(sigma_x_sq, c_x, c_y, budget, rho)
    hf = unc.hf_variance
    if unc.n2_opt >= unc.n1_opt:
        n1, n2, var = unc.n1_opt, unc.n2_opt, unc.mf_min_variance
        feasible = True
    else:
        n1 = n2 = budget / (c_x + c_y)
        var = sigma_x_sq * ((1.0 - rho**2) / n1 + rho**2 / n2)
        feasible = False
    return ConstrainedMFMCReport(
        n1=n1,
        n2=n2,
        variance=var,
        hf_variance=hf,
        unconstrained_feasible=feasible,
        beats_hf=var < hf * (1.0 - 1e-12),
    )


def scarf_bound_holds(weights: list[Fraction], values: list[Fraction], delta: Fraction) -> bool:
    """Exact check of the Scarf (1958) / Lo (1987) bound for a finite law.

    With mean ``m``, variance ``v`` and ``x = delta - m`` the bound
    ``E[(Z - delta)^+] <= (sqrt(v + x^2) - x) / 2`` is equivalent to
    ``0 <= A <= sqrt(v + x^2)`` for ``A = 2 E[(Z - delta)^+] + x = E|Z - delta|``, so it is
    decided in rational arithmetic as ``A >= 0 and A^2 <= v + x^2``.
    """
    if not weights or len(weights) != len(values):
        raise ValueError("weights and values must be nonempty and equal length")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must be nonnegative and sum to 1")
    mean = sum(w * z for w, z in zip(weights, values, strict=True))
    var = sum(w * (z - mean) ** 2 for w, z in zip(weights, values, strict=True))
    x = delta - mean
    tail = sum(w * max(z - delta, Fraction(0)) for w, z in zip(weights, values, strict=True))
    a = 2 * tail + x
    return a >= 0 and a * a <= var + x * x


def _fraction_sqrt(x: Fraction) -> Fraction:
    """Exact square root of a nonnegative rational that is a perfect square."""
    if x < 0:
        raise ValueError("negative argument")
    num, den = math.isqrt(x.numerator), math.isqrt(x.denominator)
    if num * num != x.numerator or den * den != x.denominator:
        raise ValueError("argument is not a perfect rational square")
    return Fraction(num, den)


def scarf_extremal_law(
    variance: Fraction, delta: Fraction
) -> tuple[list[Fraction], list[Fraction]]:
    """Two-point law attaining the Scarf bound (requires ``delta^2 + variance`` a rational square).

    Mean 0, variance ``variance``, atoms ``delta + r`` and ``delta - r`` with ``r = sqrt(delta^2 +
    variance)`` and weights ``(r - delta)/(2r)`` and its complement; then
    ``E[(Z - delta)^+] = (r - delta)/2``.
    """
    if variance <= 0 or delta < 0:
        raise ValueError("require variance > 0 and delta >= 0")
    r = _fraction_sqrt(delta * delta + variance)
    q = (r - delta) / (2 * r)
    return [q, 1 - q], [delta + r, delta - r]


def gaussian_preposterior_variance_exact(sigma_sq: Fraction, tau_sq: Fraction) -> Fraction:
    """Variance of the posterior mean in the Normal-Normal model, by linear regression.

    For ``theta ~ N(mu, sigma^2)`` and ``y = theta + noise`` with noise variance ``tau^2``, the
    posterior mean is affine in ``y`` with slope ``Cov(theta, y) / Var(y)``, so its variance is
    ``Cov^2 / Var(y) = sigma^4 / (sigma^2 + tau^2)``.
    """
    if sigma_sq <= 0 or tau_sq <= 0:
        raise ValueError("variances must be positive")
    cov = sigma_sq
    var_y = sigma_sq + tau_sq
    slope = cov / var_y
    return slope * slope * var_y
