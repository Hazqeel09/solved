"""Exact certificates and evaluators for tight-binding Morrison kinetics and dosing horizons.

Matches the Lean 4 formalization in ``Formal.Biophysics.KineticsResidence``:
- Exact Morrison tight-binding root, IC50 = K_i + E_T / 2, relative bias, and resolution wall
- Pulse-plus-washout Area-Under-Occupancy (AUO) closed form (integral of the one-site ODE solution)
- Delayed growth suppression in a toy exponential model (critical start time)
- Exact periodic-dosing oscillation C_max / C_min = exp(k_e tau) and therapeutic-window ceiling
- Exact concave Langmuir occupancy Jensen-gap identity (Jensen gap of constant vs. pulsed schedules)
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def morrison_complex_float(e_tot: float, i_tot: float, ki: float) -> float:
    """Physical equilibrium complex concentration solving (E - x)(I - x) = K_i x."""
    if e_tot <= 0 or i_tot < 0 or ki <= 0:
        raise ValueError("e_tot > 0, i_tot >= 0, and ki > 0 required")
    s = e_tot + i_tot + ki
    disc = (e_tot - i_tot) ** 2 + 2.0 * ki * (e_tot + i_tot) + ki**2
    return (s - math.sqrt(disc)) / 2.0


@dataclass(frozen=True)
class MorrisonWallExact:
    """Exact rational tight-binding IC50 distortion and resolution-wall bounds."""

    ic50_1: Fraction
    ic50_2: Fraction
    relative_bias_1: Fraction
    true_potency_ratio: Fraction
    observed_ic50_ratio: Fraction
    resolution_wall_upper: Fraction


def morrison_wall_exact(e_tot: Fraction, k1: Fraction, k2: Fraction) -> MorrisonWallExact:
    """Compute exact Morrison IC50s and tight-binding resolution wall for K1 < K2."""
    if e_tot <= 0 or k1 <= 0 or k2 <= 0:
        raise ValueError("e_tot, k1, and k2 must be strictly positive")
    if k1 >= k2:
        raise ValueError("k1 must be strictly less than k2")
    ic50_1 = k1 + e_tot / 2
    ic50_2 = k2 + e_tot / 2
    return MorrisonWallExact(
        ic50_1=ic50_1,
        ic50_2=ic50_2,
        relative_bias_1=e_tot / (2 * k1),
        true_potency_ratio=k2 / k1,
        observed_ic50_ratio=ic50_2 / ic50_1,
        resolution_wall_upper=1 + 2 * (k2 - k1) / e_tot,
    )


@dataclass(frozen=True)
class PulseWashoutReport:
    """Floating-point evaluation of reversible pulse-plus-washout occupancy."""

    theta_eq: float
    k_obs: float
    peak_occ: float
    auo_on: float
    auo_off: float
    auo_total: float
    auo_lower_eq: float
    auo_upper_ceiling: float


def pulse_washout_auo(ligand: float, kd: float, koff: float, duration: float) -> PulseWashoutReport:
    """Evaluate the closed-form onset and total pulse+washout AUO at fixed K_d (floats)."""
    if ligand <= 0 or kd <= 0 or koff <= 0 or duration <= 0:
        raise ValueError("ligand, kd, koff, and duration must be strictly positive")
    theta = ligand / (ligand + kd)
    kobs = koff * (1.0 + ligand / kd)
    one_minus_exp = -math.expm1(-kobs * duration)
    peak = theta * one_minus_exp
    auo_on = theta * (duration - one_minus_exp / kobs)
    auo_off = peak / koff
    return PulseWashoutReport(
        theta_eq=theta,
        k_obs=kobs,
        peak_occ=peak,
        auo_on=auo_on,
        auo_off=auo_off,
        auo_total=auo_on + auo_off,
        auo_lower_eq=theta * duration,
        auo_upper_ceiling=(ligand / kd) * duration,
    )


def delayed_suppression_critical_delay_exact(
    t_peak: Fraction, growth_rate: Fraction, efficacy: Fraction, target_log_reduction: Fraction
) -> Fraction:
    """Critical start time t0* = T_p - Delta / (epsilon * r) in the toy exponential-suppression model."""
    if (
        t_peak <= 0
        or growth_rate <= 0
        or efficacy <= 0
        or efficacy > 1
        or target_log_reduction <= 0
    ):
        raise ValueError("invalid timing parameters")
    return t_peak - target_log_reduction / (efficacy * growth_rate)


def periodic_dosing_max_interval(ke: float, c_eff: float, c_tox: float) -> float:
    """Exact maximum dosing interval tau_max = ln(C_tox / C_eff) / k_e."""
    if ke <= 0 or c_eff <= 0 or c_tox <= c_eff:
        raise ValueError("require ke > 0 and 0 < c_eff < c_tox")
    return math.log(c_tox / c_eff) / ke


@dataclass(frozen=True)
class InfusionDominanceExact:
    """Exact rational Jensen-gap decomposition for concave Langmuir receptor occupancy."""

    mean_conc: Fraction
    var_conc: Fraction
    infusion_occ: Fraction
    pulsatile_occ: Fraction
    exact_gap: Fraction
    variance_lower_bound: Fraction


def infusion_dominance_exact(
    weights: list[Fraction], concs: list[Fraction], kd: Fraction
) -> InfusionDominanceExact:
    """Compute exact rational occupancy gap between constant-rate infusion and pulsatile dosing."""
    if kd <= 0:
        raise ValueError("kd must be strictly positive")
    if not weights or len(weights) != len(concs):
        raise ValueError("weights and concs must be nonempty and equal length")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must be nonnegative and sum to 1")
    if any(c < 0 for c in concs):
        raise ValueError("concentrations must be nonnegative")

    cbar = sum(w * c for w, c in zip(weights, concs, strict=True))
    var_c = sum(w * (c - cbar) ** 2 for w, c in zip(weights, concs, strict=True))
    cmax = max(concs)
    infusion = cbar / (cbar + kd)
    pulsatile = sum(w * (c / (c + kd)) for w, c in zip(weights, concs, strict=True))
    exact_gap = (kd / ((cbar + kd) ** 2)) * sum(
        w * ((c - cbar) ** 2) / (c + kd) for w, c in zip(weights, concs, strict=True)
    )
    var_lb = (kd / (((cbar + kd) ** 2) * (cmax + kd))) * var_c
    return InfusionDominanceExact(
        mean_conc=cbar,
        var_conc=var_c,
        infusion_occ=infusion,
        pulsatile_occ=pulsatile,
        exact_gap=exact_gap,
        variance_lower_bound=var_lb,
    )


def morrison_root_bracket(
    e_tot: Fraction, i_tot: Fraction, ki: Fraction, iterations: int = 60
) -> tuple[Fraction, Fraction]:
    """Exact rational bracket of the physical Morrison root by bisection on the mass-action equation.

    Uses only `f(x) = (E - x)(I - x) - K x` on `[0, min(E, I)]`, where `f(0) = E I >= 0` and
    `f(min(E, I)) = -K min(E, I) <= 0`, so the bracket contains the unique physical root
    (Lean: `morrison_root_unique`).  It does not use the quadratic-formula expression.
    """
    if e_tot <= 0 or i_tot < 0 or ki <= 0:
        raise ValueError("e_tot > 0, i_tot >= 0, and ki > 0 required")
    lo, hi = Fraction(0), min(e_tot, i_tot)

    def f(x: Fraction) -> Fraction:
        return (e_tot - x) * (i_tot - x) - ki * x

    for _ in range(iterations):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi
