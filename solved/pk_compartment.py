"""Exact oracles for one-compartment IV-bolus repeated dosing (textbook linear PK).

Modelling assumptions: instantaneous bolus into one well-mixed volume V, first-order
elimination at rate k, equal doses D every tau, r = exp(-k tau). These functions are
mathematical oracles for the stated model only; they make no dosing recommendations.
Parameters are taken as the decay factor ``r`` (a Fraction in (0, 1)) wherever exactness is
needed, because exp(-k tau) is irrational for rational k, tau.
"""

from __future__ import annotations

import math
from fractions import Fraction


def _check_r(r: Fraction) -> None:
    if not (0 < r < 1):
        raise ValueError("decay factor r must satisfy 0 < r < 1")


def post_dose_peaks(dose: Fraction, volume: Fraction, r: Fraction, n: int) -> list[Fraction]:
    """Peaks p_1..p_n from the recursion p_{j+1} = p_j r + D/V, p_0 = 0 (decay, then bolus)."""
    _check_r(r)
    if dose <= 0 or volume <= 0 or n < 0:
        raise ValueError("require dose > 0, volume > 0, n >= 0")
    c0 = dose / volume
    peaks: list[Fraction] = []
    p = Fraction(0)
    for _ in range(n):
        p = p * r + c0
        peaks.append(p)
    return peaks


def closed_form_peak(dose: Fraction, volume: Fraction, r: Fraction, n: int) -> Fraction:
    """(D/V)(1 - r^n)/(1 - r)."""
    _check_r(r)
    if dose <= 0 or volume <= 0 or n < 0:
        raise ValueError("require dose > 0, volume > 0, n >= 0")
    return (dose / volume) * (1 - r**n) / (1 - r)


def steady_state_peak_trough(
    dose: Fraction, volume: Fraction, r: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (C_ss, C_ss * r): steady-state peak and trough."""
    _check_r(r)
    if dose <= 0 or volume <= 0:
        raise ValueError("require dose > 0, volume > 0")
    c_ss = dose / volume / (1 - r)
    return c_ss, c_ss * r


def loading_dose(dose: Fraction, r: Fraction) -> Fraction:
    """D_L = D / (1 - r), so that D_L / V = C_ss."""
    _check_r(r)
    if dose <= 0:
        raise ValueError("dose must be positive")
    return dose / (1 - r)


def admissible_dose_bounds(
    c_eff: Fraction, c_tox: Fraction, volume: Fraction, r: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (lo, hi) = (C_eff V (1-r)/r, C_tox V (1-r)); D is admissible iff lo <= D <= hi.

    Admissible means steady-state trough C_ss r >= C_eff and steady-state peak C_ss <= C_tox.
    The window is non-empty iff r >= C_eff / C_tox.
    """
    _check_r(r)
    if not (0 < c_eff < c_tox) or volume <= 0:
        raise ValueError("require 0 < c_eff < c_tox and volume > 0")
    return c_eff * volume * (1 - r) / r, c_tox * volume * (1 - r)


def max_interval(c_eff: float, c_tox: float, k_elim: float) -> float:
    """ln(C_tox / C_eff) / k: largest tau with a non-empty admissible dose window (float)."""
    if not (0.0 < c_eff < c_tox) or k_elim <= 0.0:
        raise ValueError("require 0 < c_eff < c_tox and k_elim > 0")
    return math.log(c_tox / c_eff) / k_elim


def half_life_fraction(num_half_lives: int) -> Fraction:
    """1 - (1/2)^m: fraction of C_ss reached at elapsed time m * t_half (peak after n doses
    with n tau = m t_half)."""
    if num_half_lives < 0:
        raise ValueError("num_half_lives must be nonnegative")
    return Fraction(1) - Fraction(1, 2) ** num_half_lives


def steady_state_auc(dose: Fraction, volume: Fraction, k_elim: Fraction) -> Fraction:
    """AUC over one steady-state interval, D / (k V) = D / CL (independent of tau)."""
    if dose <= 0 or volume <= 0 or k_elim <= 0:
        raise ValueError("require positive dose, volume, k_elim")
    return dose / (k_elim * volume)


def average_concentration(
    dose: Fraction, volume: Fraction, k_elim: Fraction, tau: Fraction
) -> Fraction:
    """C_avg = AUC / tau."""
    if tau <= 0:
        raise ValueError("tau must be positive")
    return steady_state_auc(dose, volume, k_elim) / tau
