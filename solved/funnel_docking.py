"""Exact rational and floating-point oracles for conical funnel docking capture barriers."""

from __future__ import annotations

import math
from fractions import Fraction


def funnel_sliding_margin(beta: float, mu: float) -> tuple[float, bool]:
    """Return (cos(beta) - mu*sin(beta), strictly non-jamming iff tan(beta) < 1 / mu)."""
    if not (0.0 < beta < math.pi / 2.0) or mu <= 0.0:
        raise ValueError("require 0 < beta < pi / 2 and mu > 0")
    margin = math.cos(beta) - mu * math.sin(beta)
    return margin, margin > 0.0


def ballistic_drop_capture(
    g: float, h_drop: float, v_z: float, v_r: float, e_r: float, r_eff: float
) -> tuple[float, float, bool]:
    """Return (free-fall time, landing radial offset, captured inside r_eff)."""
    if g <= 0.0 or h_drop < 0.0 or v_z < 0.0 or v_r < 0.0 or e_r < 0.0 or r_eff <= 0.0:
        raise ValueError("invalid physical parameters for ballistic capture")
    t_fall = (-v_z + math.sqrt(v_z * v_z + 2.0 * g * h_drop)) / g
    landing_r = e_r + v_r * t_fall
    return t_fall, landing_r, landing_r <= r_eff


def inelastic_rebound_height(
    restitution: Fraction, h_drop: Fraction, v0: Fraction, g: Fraction
) -> Fraction:
    """Exact normal rebound height ceiling e^2 * (h_drop + v0^2 / (2 g))."""
    if not (0 <= restitution < 1) or h_drop < 0 or v0 < 0 or g <= 0:
        raise ValueError("require 0 <= e < 1, h_drop >= 0, v0 >= 0, g > 0")
    return (restitution**2) * (h_drop + (v0**2) / (2 * g))


def magnetic_capture_radius_sq(c_mag: Fraction, d0: Fraction, f_fric: Fraction) -> Fraction:
    """Exact squared centering basin radius C_m / F_fric - d0^2 (may be <= 0 if no basin)."""
    if c_mag <= 0 or d0 <= 0 or f_fric <= 0:
        raise ValueError("require c_mag > 0, d0 > 0, f_fric > 0")
    return c_mag / f_fric - d0**2


def min_nonjamming_funnel_depth(r_eff: Fraction, mu: Fraction) -> Fraction:
    """Exact infimum funnel height mu * R_eff required by anti-jamming tan(beta) < 1 / mu."""
    if r_eff <= 0 or mu <= 0:
        raise ValueError("require r_eff > 0 and mu > 0")
    return mu * r_eff
