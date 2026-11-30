"""Exact certificates and evaluators for enthalpy-entropy compensation and thermodynamic windows.

Matches the Lean 4 formalization in ``Formal.Physics.ThermoComp``:
- Exact finite-sample Krug-Hunter-Grieger van 't Hoff OLS covariance, harmonic-mean slope,
  exact squared correlation, and Popoviciu narrow-window spurious-EEC floor
- Exact constant-DeltaCp Gibbs-Helmholtz stability window and sharp two-sided quadratic envelopes
- Exact Gibbs-Bogoliubov-Peierls free-energy identities and KL reorganization penalty
- Exact symmetrized Jeffreys work-dissipation identity
- Exact isoequilibrium compensation detuning law
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class VantHoffEECExact:
    """Exact rational Krug-Hunter-Grieger van 't Hoff statistical EEC diagnostics."""

    t_harmonic: Fraction
    x_bar: Fraction
    s_x2: Fraction
    rho_sq: Fraction
    popoviciu_sx2_upper: Fraction
    spurious_rho_sq_floor: Fraction


def vant_hoff_eec_exact(temperatures: list[Fraction]) -> VantHoffEECExact:
    """Compute exact harmonic-mean slope, OLS correlation^2, and narrow-window spurious EEC floor."""
    if len(temperatures) < 2:
        raise ValueError("need at least 2 temperatures")
    if any(t <= 0 for t in temperatures):
        raise ValueError("temperatures must be strictly positive")
    xs = [Fraction(1) / t for t in temperatures]
    n = Fraction(len(xs))
    x_bar = sum(xs) / n
    s_xx = sum((x - x_bar) ** 2 for x in xs)
    if s_xx == 0:
        raise ValueError("temperatures must not all be equal")
    s_x2 = s_xx / n
    t_min, t_max = min(temperatures), max(temperatures)
    rho_sq = (x_bar**2) / (x_bar**2 + s_x2)
    pop_ub = ((t_max - t_min) / (2 * t_min * t_max)) ** 2
    floor = Fraction(1) / (1 + ((t_max - t_min) / (2 * t_min)) ** 2)
    return VantHoffEECExact(
        t_harmonic=Fraction(1) / x_bar,
        x_bar=x_bar,
        s_x2=s_x2,
        rho_sq=rho_sq,
        popoviciu_sx2_upper=pop_ub,
        spurious_rho_sq_floor=floor,
    )


@dataclass(frozen=True)
class HeatCapacityEnvelope:
    """Constant-DeltaCp Gibbs-Helmholtz stability and sharp two-sided quadratic envelopes."""

    dg_peak: float
    dg_t: float
    loss: float
    lower_quad: float
    upper_quad: float


def heat_capacity_window_eval(
    dh_s: float, dcp: float, t_s: float, temp: float
) -> HeatCapacityEnvelope:
    """Evaluate constant-DeltaCp stability and two-sided quadratic stability envelopes."""
    if dcp <= 0 or t_s <= 0 or temp <= 0:
        raise ValueError("dcp, t_s, and temp must be strictly positive")
    dg_t = dh_s + dcp * ((temp - t_s) - temp * math.log(temp / t_s))
    loss = dh_s - dg_t
    lo = (dcp / (2.0 * max(temp, t_s))) * ((temp - t_s) ** 2)
    hi = (dcp / (2.0 * min(temp, t_s))) * ((temp - t_s) ** 2)
    return HeatCapacityEnvelope(dg_peak=dh_s, dg_t=dg_t, loss=loss, lower_quad=lo, upper_quad=hi)


@dataclass(frozen=True)
class GibbsBogoliubovReport:
    """Exact Boltzmann free-energy, KL reorganization, and Jeffreys work-dissipation report."""

    f0: float
    f1: float
    df: float
    avg0_dh: float
    avg1_dh: float
    kl_0_1: float
    kl_1_0: float
    reorg_free_energy: float
    jeffreys_dissipation: float


def gibbs_bogoliubov_eval(h0: list[float], dh: list[float], beta: float) -> GibbsBogoliubovReport:
    """Evaluate exact Gibbs-Bogoliubov-Peierls identities and reorganization free energy."""
    if beta <= 0:
        raise ValueError("beta must be strictly positive")
    if not h0 or len(h0) != len(dh):
        raise ValueError("h0 and dh must be nonempty and equal length")
    h1 = [a + b for a, b in zip(h0, dh, strict=True)]

    def _boltz(energies: list[float]) -> tuple[list[float], float]:
        shift = min(energies)
        ws = [math.exp(-beta * (e - shift)) for e in energies]
        z_shifted = sum(ws)
        probs = [w / z_shifted for w in ws]
        fe = shift - math.log(z_shifted) / beta
        return probs, fe

    p0, f0 = _boltz(h0)
    p1, f1 = _boltz(h1)
    avg0_dh = sum(p * d for p, d in zip(p0, dh, strict=True))
    avg1_dh = sum(p * d for p, d in zip(p1, dh, strict=True))
    kl_0_1 = sum(a * math.log(a / b) for a, b in zip(p0, p1, strict=True))
    kl_1_0 = sum(b * math.log(b / a) for a, b in zip(p0, p1, strict=True))
    s0 = -sum(a * math.log(a) for a in p0)
    s1 = -sum(b * math.log(b) for b in p1)
    avg0_h0 = sum(a * e for a, e in zip(p0, h0, strict=True))
    avg1_h0 = sum(b * e for b, e in zip(p1, h0, strict=True))
    reorg = (avg1_h0 - avg0_h0) - (s1 - s0) / beta
    return GibbsBogoliubovReport(
        f0=f0,
        f1=f1,
        df=f1 - f0,
        avg0_dh=avg0_dh,
        avg1_dh=avg1_dh,
        kl_0_1=kl_0_1,
        kl_1_0=kl_1_0,
        reorg_free_energy=reorg,
        jeffreys_dissipation=(kl_0_1 + kl_1_0) / beta,
    )


def isoequilibrium_detuning_exact(
    dg0: Fraction, t_c: Fraction, ds: Fraction, temp: Fraction
) -> tuple[Fraction, Fraction]:
    """Exact free energy DeltaG(T) and detuning gap |DeltaG(T) - DeltaG0| under linear EEC."""
    if t_c <= 0:
        raise ValueError("compensation temperature t_c must be strictly positive")
    dh = dg0 + t_c * ds
    dg = dh - temp * ds
    return dg, abs(dg - dg0)
