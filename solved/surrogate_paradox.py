"""Exact evaluators for the correlation transitivity cone, Simpson reversal and Manski bounds.

Matches the Lean 4 module ``Formal.Stats.SurrogateParadox``:
- the correlation transitivity cone for three standardized variables (Olkin 1981; Langford,
  Schwertman and Owens 2001) with its 4-point witness. This is a statement about correlations
  only, not the causal surrogate paradox of Chen, Geng and Jia (2007)
- a linear mediation identity that holds under the OLS normal equation
- two-stratum Simpson aggregation and a necessary condition for reversal
- Manski worst-case mean and ATE bounds for bounded outcomes, with attaining missing means
- an elementary omitted-variable bound
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class SurrogateConeReport:
    """Exact correlation-cone bounds on treatment-outcome correlation rho_TY."""

    rho_ts: float
    rho_sy: float
    lower_bound: float
    upper_bound: float
    paradox_impossible: bool
    sum_sq: float


def surrogate_cone_eval(rho_ts: float, rho_sy: float) -> SurrogateConeReport:
    """Evaluate exact 3x3 correlation-cone bounds on rho_TY given (rho_TS, rho_SY)."""
    if not (-1.0 <= rho_ts <= 1.0) or not (-1.0 <= rho_sy <= 1.0):
        raise ValueError("correlations must lie in [-1, 1]")
    rad = math.sqrt(max(0.0, (1.0 - rho_ts**2) * (1.0 - rho_sy**2)))
    center = rho_ts * rho_sy
    sum_sq = rho_ts**2 + rho_sy**2
    return SurrogateConeReport(
        rho_ts=rho_ts,
        rho_sy=rho_sy,
        lower_bound=center - rad,
        upper_bound=center + rad,
        paradox_impossible=(rho_ts > 0.0 and rho_sy > 0.0 and sum_sq > 1.0),
        sum_sq=sum_sq,
    )


@dataclass(frozen=True)
class SimpsonExact:
    """Exact rational two-stratum Simpson aggregation diagnostics."""

    delta_agg: Fraction
    min_stratum_effect: Fraction
    min_imbalance_floor: Fraction | None
    imbalance: Fraction
    reversed_sign: bool


def simpson_analysis_exact(
    b1: Fraction, b2: Fraction, d1: Fraction, d2: Fraction, p: Fraction, q: Fraction
) -> SimpsonExact:
    """Evaluate exact two-stratum aggregate effect and minimum stratum-imbalance floor."""
    if d1 <= 0 or d2 <= 0:
        raise ValueError("within-stratum effects d1, d2 must be strictly positive")
    if not (0 <= p <= 1) or not (0 <= q <= 1):
        raise ValueError("stratum proportions p, q must lie in [0, 1]")
    delta_agg = p * d1 + (1 - p) * d2 + (p - q) * (b1 - b2)
    m_eff = min(d1, d2)
    floor = None if b1 == b2 else m_eff / abs(b1 - b2)
    return SimpsonExact(
        delta_agg=delta_agg,
        min_stratum_effect=m_eff,
        min_imbalance_floor=floor,
        imbalance=abs(p - q),
        reversed_sign=delta_agg < 0,
    )


@dataclass(frozen=True)
class ManskiATEExact:
    """Exact rational Manski nonparametric partial-identification bounds for ATE."""

    ate_lower: Fraction
    ate_upper: Fraction
    width: Fraction
    sign_identified_positive: bool
    missingness_wall_hit: bool


def manski_ate_exact(
    a: Fraction,
    b: Fraction,
    q1: Fraction,
    q0: Fraction,
    mu_obs1: Fraction,
    mu_obs0: Fraction,
) -> ManskiATEExact:
    """Compute exact rational Manski worst-case ATE interval and sign-identifiability status."""
    if a >= b:
        raise ValueError("require a < b")
    if not (0 <= q1 <= 1) or not (0 <= q0 <= 1):
        raise ValueError("missingness rates q1, q0 must lie in [0, 1]")
    if not (a <= mu_obs1 <= b) or not (a <= mu_obs0 <= b):
        raise ValueError("observed means must lie in [a, b]")
    lo1 = (1 - q1) * mu_obs1 + q1 * a
    hi1 = (1 - q1) * mu_obs1 + q1 * b
    lo0 = (1 - q0) * mu_obs0 + q0 * a
    hi0 = (1 - q0) * mu_obs0 + q0 * b
    ate_lo = lo1 - hi0
    ate_hi = hi1 - lo0
    return ManskiATEExact(
        ate_lower=ate_lo,
        ate_upper=ate_hi,
        width=ate_hi - ate_lo,
        sign_identified_positive=ate_lo > 0,
        missingness_wall_hit=(q1 + q0) >= 1,
    )


def correlation_triple_feasible(rho_ts: Fraction, rho_sy: Fraction, rho_ty: Fraction) -> bool:
    """Exact test of the correlation transitivity cone (Olkin 1981).

    A triple of correlations is the correlation triple of some random vector iff its 3x3
    matrix is positive semidefinite, i.e. each |rho| <= 1 and
    ``(rho_ty - rho_ts * rho_sy)**2 <= (1 - rho_ts**2) * (1 - rho_sy**2)``.
    """
    if any(abs(r) > 1 for r in (rho_ts, rho_sy, rho_ty)):
        return False
    return (rho_ty - rho_ts * rho_sy) ** 2 <= (1 - rho_ts**2) * (1 - rho_sy**2)


def manski_attaining_means(
    a: Fraction, b: Fraction
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    """Missing-part means ``(m1, m0)`` attaining the ATE lower and upper endpoints.

    Returns ``((a, b), (b, a))``: the lower endpoint is attained with the treated missing mean at
    ``a`` and the control missing mean at ``b``; the upper endpoint the other way round.
    """
    if a >= b:
        raise ValueError("require a < b")
    return (a, b), (b, a)
