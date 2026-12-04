"""Exact rational and numerical oracles for Landauer, Carnot, Curzon-Ahlborn, and Sagawa-Ueda."""

from __future__ import annotations

import math
from fractions import Fraction


def landauer_heat_floor(kb: float, temp: float, bits: int) -> float:
    """Return Landauer erasure heat floor n * kB * T * ln(2)."""
    if kb <= 0.0 or temp <= 0.0 or bits < 1:
        raise ValueError("require kb > 0, temp > 0, and bits >= 1")
    return float(bits) * kb * temp * math.log(2.0)


def carnot_and_curzon_ahlborn(
    temp_cold: float, temp_hot: float, conductance_k: float = 1.0
) -> tuple[float, float, float]:
    """Return (eta_carnot, eta_curzon_ahlborn, max_endoreversible_power)."""
    if temp_cold <= 0.0 or temp_hot <= temp_cold or conductance_k <= 0.0:
        raise ValueError("require 0 < temp_cold < temp_hot and conductance_k > 0")
    eta_c = 1.0 - temp_cold / temp_hot
    eta_ca = 1.0 - math.sqrt(temp_cold / temp_hot)
    p_max = 0.5 * conductance_k * ((math.sqrt(temp_hot) - math.sqrt(temp_cold)) ** 2)
    return eta_c, eta_ca, p_max


def maxwell_demon_net_bound(
    delta_f: Fraction, kb_temp: Fraction, mutual_info: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (feedback_work_ceiling, closed_cycle_ceiling = -delta_f)."""
    if kb_temp <= 0 or mutual_info < 0:
        raise ValueError("require kb_temp > 0 and mutual_info >= 0")
    w_su = -delta_f + kb_temp * mutual_info
    w_erase = kb_temp * mutual_info
    return w_su, w_su - w_erase
