"""Exact arithmetic and floating-point oracles for multi-dose pharmacokinetic compartments."""

from __future__ import annotations

import math
from fractions import Fraction


def multidose_steady_state(
    dose: float, volume: float, k_elim: float, tau: float, n_doses: int
) -> tuple[float, float, float, float]:
    """Return (n-th peak, steady-state peak C_ss, steady-state trough, loading dose D_L)."""
    if dose <= 0.0 or volume <= 0.0 or k_elim <= 0.0 or tau <= 0.0 or n_doses < 1:
        raise ValueError("require positive PK parameters and n_doses >= 1")
    r = math.exp(-k_elim * tau)
    c0 = dose / volume
    c_ss = c0 / (1.0 - r)
    c_n = c_ss * (1.0 - r**n_doses)
    c_trough = c_ss * r
    d_load = dose / (1.0 - r)
    return c_n, c_ss, c_trough, d_load


def max_safe_dosing_interval(c_eff: float, c_tox: float, k_elim: float) -> float:
    """Exact maximum dosing interval ln(C_tox / C_eff) / k_elim preserving therapeutic window."""
    if not (0.0 < c_eff < c_tox) or k_elim <= 0.0:
        raise ValueError("require 0 < c_eff < c_tox and k_elim > 0")
    return math.log(c_tox / c_eff) / k_elim


def half_life_steady_state_fraction(num_half_lives: int) -> Fraction:
    """Exact steady-state attainment fraction 1 - (1/2)^m after m half-lives."""
    if num_half_lives < 0:
        raise ValueError("num_half_lives must be nonnegative")
    return Fraction(1) - Fraction(1, 2) ** num_half_lives


def clearance_auc_and_cavg(
    dose: Fraction, volume: Fraction, k_elim: Fraction, tau: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (steady-state interval AUC = D / (k V), average concentration C_avg = AUC / tau)."""
    if dose <= 0 or volume <= 0 or k_elim <= 0 or tau <= 0:
        raise ValueError("require positive dose, volume, k_elim, and tau")
    cl = k_elim * volume
    auc = dose / cl
    return auc, auc / tau
