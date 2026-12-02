"""Exact perch-and-ambush energy reduction, Erlang-B blocking, and Peclet flux bounds."""

from __future__ import annotations

import math
from fractions import Fraction


def perch_power_ratio(duty_rho: Fraction, p_fly: Fraction, p_idle: Fraction) -> Fraction:
    """Exact average power ratio P_perch / P_fly = rho + (1 - rho) * (P_idle / P_fly)."""
    if duty_rho < 0 or duty_rho > 1:
        raise ValueError("duty_rho must lie in [0, 1]")
    if p_fly <= 0 or p_idle < 0 or p_idle >= p_fly:
        raise ValueError("must satisfy 0 <= p_idle < p_fly")
    return duty_rho + (1 - duty_rho) * (p_idle / p_fly)


def erlang_b_blocking(servers: int, offered_traffic: Fraction) -> Fraction:
    """Exact rational Erlang-B blocking probability for k = 1 or k = 2 servers."""
    if offered_traffic <= 0:
        raise ValueError("offered_traffic must be strictly positive")
    if servers == 1:
        return offered_traffic / (1 + offered_traffic)
    if servers == 2:
        half_sq = (offered_traffic * offered_traffic) / 2
        return half_sq / (1 + offered_traffic + half_sq)
    raise ValueError("servers must be 1 or 2")


def alternating_zero_downtime_rate(
    battery_energy: Fraction, sorties_per_pack: Fraction, charge_power: Fraction
) -> Fraction:
    """Exact maximum arrival rate N * P_chg / E for zero recharge blocking across 2 agents."""
    if battery_energy <= 0 or sorties_per_pack <= 0 or charge_power <= 0:
        raise ValueError("battery_energy, sorties_per_pack, and charge_power must be positive")
    return (sorties_per_pack * charge_power) / battery_energy


def peclet_flux_gain(peclet: float) -> float:
    """Exact drift-diffusion Peclet flux enhancement G(Pe) = Pe / (1 - exp(-Pe))."""
    if peclet <= 0.0:
        raise ValueError("peclet number must be strictly positive")
    return peclet / (1.0 - math.exp(-peclet))


def sortie_capacity(
    battery_energy: Fraction, reserve_frac: Fraction, p_fly: Fraction, sortie_time: Fraction
) -> Fraction:
    """Exact usable sortie count (1 - reserve_frac) * E / (P_fly * T_s)."""
    if battery_energy <= 0 or p_fly <= 0 or sortie_time <= 0:
        raise ValueError("battery_energy, p_fly, and sortie_time must be positive")
    if reserve_frac < 0 or reserve_frac >= 1:
        raise ValueError("reserve_frac must lie in [0, 1)")
    return ((1 - reserve_frac) * battery_energy) / (p_fly * sortie_time)
