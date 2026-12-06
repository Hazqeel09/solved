"""Erlang-B blocking probability (exact, from its definition) and elementary perch-queue algebra."""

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


def erlang_b(servers: int, offered_traffic: Fraction) -> Fraction:
    """Exact Erlang-B blocking probability from the definition.

    B(n, a) = (a^n / n!) / sum_{k=0}^{n} a^k / k!, for integer n >= 0 and a > 0.
    """
    if not isinstance(servers, int) or isinstance(servers, bool) or servers < 0:
        raise ValueError("servers must be a nonnegative integer")
    if offered_traffic <= 0:
        raise ValueError("offered_traffic must be strictly positive")
    a = Fraction(offered_traffic)
    term = Fraction(1)
    total = Fraction(1)
    for k in range(1, servers + 1):
        term = term * a / k
        total += term
    return term / total


def erlang_b_recursive(servers: int, offered_traffic: Fraction) -> Fraction:
    """Erlang-B via the recursion B(n) = a B(n-1) / (n + a B(n-1)), B(0) = 1."""
    if not isinstance(servers, int) or isinstance(servers, bool) or servers < 0:
        raise ValueError("servers must be a nonnegative integer")
    if offered_traffic <= 0:
        raise ValueError("offered_traffic must be strictly positive")
    a = Fraction(offered_traffic)
    b = Fraction(1)
    for n in range(1, servers + 1):
        b = a * b / (n + a * b)
    return b


def erlang_b_blocking(servers: int, offered_traffic: Fraction) -> Fraction:
    """Erlang-B blocking probability for 1 or 2 servers (delegates to :func:`erlang_b`)."""
    if servers not in (1, 2):
        raise ValueError("servers must be 1 or 2")
    return erlang_b(servers, offered_traffic)


def alternating_zero_downtime_rate(
    battery_energy: Fraction, sorties_per_pack: Fraction, charge_power: Fraction
) -> Fraction:
    """Exact maximum arrival rate N * P_chg / E for zero recharge blocking across 2 agents."""
    if battery_energy <= 0 or sorties_per_pack <= 0 or charge_power <= 0:
        raise ValueError("battery_energy, sorties_per_pack, and charge_power must be positive")
    return (sorties_per_pack * charge_power) / battery_energy


def peclet_flux_gain(peclet: float) -> float:
    """Floating-point (non-certificate) evaluation of G(Pe) = Pe / (1 - exp(-Pe))."""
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
