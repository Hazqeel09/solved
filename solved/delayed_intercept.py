"""Exact delayed-intercept miss-distance floors, actuator lag, ZEM feasibility, and coast cutoff."""

from __future__ import annotations

import math
from fractions import Fraction


def latency_squared_miss_floor(a_evader: Fraction, delay: Fraction) -> Fraction:
    """Exact irreducible worst-case evasive miss floor (1/2) * a_e * tau^2."""
    if a_evader < 0 or delay < 0:
        raise ValueError("a_evader and delay must be non-negative")
    return (a_evader * delay * delay) / 2


def actuator_lag_deficit(a_pursuer: float, tau_a: float, t: float) -> float:
    """Exact first-order actuator-lag displacement deficit a_p * tau_a * (t - tau_a (1 - exp(-t/tau_a)))."""
    if a_pursuer <= 0.0 or tau_a <= 0.0 or t <= 0.0:
        raise ValueError("a_pursuer, tau_a, and t must be strictly positive")
    return a_pursuer * tau_a * (t - tau_a * (1.0 - math.exp(-t / tau_a)))


def max_feasible_delay(r_cap: float, noise_margin: float, a_evader: float) -> float:
    """Exact ZEM capture latency ceiling sqrt(2 * (R_cap - noise_margin) / a_e)."""
    if a_evader <= 0.0 or noise_margin < 0.0 or noise_margin >= r_cap:
        raise ValueError("must satisfy a_evader > 0 and 0 <= noise_margin < r_cap")
    return math.sqrt(2.0 * (r_cap - noise_margin) / a_evader)


def pursuit_closure_time(d0: float, a_pursuer: float, a_evader: float) -> float:
    """Exact intercept time sqrt(2 * d0 / (a_p - a_e)) from rest when a_p > a_e."""
    if d0 <= 0.0 or a_pursuer <= a_evader:
        raise ValueError("must satisfy d0 > 0 and a_pursuer > a_evader")
    return math.sqrt(2.0 * d0 / (a_pursuer - a_evader))


def ballistic_coast_range_threshold(
    v_close: float, wake_deflection: float, a_evader: float
) -> float:
    """Exact terminal range threshold V_c * sqrt(2 * w_active / a_e) where coasting reduces miss."""
    if v_close <= 0.0 or wake_deflection <= 0.0 or a_evader <= 0.0:
        raise ValueError("v_close, wake_deflection, and a_evader must be strictly positive")
    return v_close * math.sqrt(2.0 * wake_deflection / a_evader)
