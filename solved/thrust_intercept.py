"""Exact rational and floating-point oracles for underactuated thrust-vectoring intercept limits."""

from __future__ import annotations

import math
from fractions import Fraction


def coupled_lateral_accel_ceiling(
    g: float, a_max: float, a_z: float, theta_max: float
) -> tuple[float, float, float]:
    """Return (thrust-circle bound, tilt-cone bound, coupled min ceiling) for a_z in [0, a_max - g]."""
    if g <= 0.0 or a_max <= g or not (0.0 <= a_z <= a_max - g):
        raise ValueError("require g > 0, a_max > g, and 0 <= a_z <= a_max - g")
    if not (0.0 < theta_max < math.pi / 2.0):
        raise ValueError("require 0 < theta_max < pi / 2")
    circle = math.sqrt(max(0.0, a_max * a_max - (g + a_z) ** 2))
    cone = (g + a_z) * math.tan(theta_max)
    return circle, cone, min(circle, cone)


def slew_blind_miss_inflation(
    theta: Fraction, omega_max: Fraction, tau: Fraction, a_evade: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (minimum slew time 2*theta/omega_max, exact extra evasive miss distance)."""
    if theta <= 0 or omega_max <= 0 or tau < 0 or a_evade <= 0:
        raise ValueError("require theta > 0, omega_max > 0, tau >= 0, a_evade > 0")
    tau_slew = 2 * theta / omega_max
    delta_miss = Fraction(1, 2) * a_evade * ((tau + tau_slew) ** 2 - tau**2)
    return tau_slew, delta_miss


def required_hover_sprint_twr(g: float, a_xy: float) -> float:
    """Minimum thrust-to-weight ratio sqrt(1 + (a_xy / g)^2) to sustain level lateral sprint."""
    if g <= 0.0 or a_xy < 0.0:
        raise ValueError("require g > 0 and a_xy >= 0")
    return math.hypot(1.0, a_xy / g)


def ceiling_suction_ratio(
    c_suct: Fraction, clearance: Fraction, rotor_radius: Fraction
) -> Fraction:
    """Exact Cheeseman-Bennett image-sink suction ratio c_suct / (1 + (z_c / R)^2)."""
    if c_suct <= 0 or clearance < 0 or rotor_radius <= 0:
        raise ValueError("require c_suct > 0, clearance >= 0, rotor_radius > 0")
    return c_suct / (1 + (clearance / rotor_radius) ** 2)


def ceiling_escape_feasible(
    c_suct: Fraction, clearance: Fraction, rotor_radius: Fraction, idle_twr: Fraction
) -> tuple[Fraction, bool]:
    """Return (net downward escape factor 1 - (1 + s) r_idle, strictly positive escape)."""
    if not (0 < idle_twr < 1):
        raise ValueError("idle_twr must lie strictly in (0, 1)")
    s = ceiling_suction_ratio(c_suct, clearance, rotor_radius)
    margin = 1 - (1 + s) * idle_twr
    return margin, margin > 0


def tilted_axial_inflow_positive(v_x: float, v_z: float, theta: float) -> tuple[float, bool]:
    """Return (normal axial inflow V_z cos theta + V_x sin theta, strictly in upward-suction cone)."""
    if not (0.0 <= theta < math.pi / 2.0):
        raise ValueError("require 0 <= theta < pi / 2")
    v_perp = v_z * math.cos(theta) + v_x * math.sin(theta)
    return v_perp, v_perp > 0.0
