"""Exact Rankine-Froude rotor inflow, Stokes relaxation, suction funneling, and bluff-body bounds."""

from __future__ import annotations

import math
from fractions import Fraction


def hover_induced_velocity(thrust: float, density: float, area: float) -> float:
    """Rankine-Froude hover induced velocity v_h = sqrt(T / (2 rho A))."""
    if thrust <= 0.0 or density <= 0.0 or area <= 0.0:
        raise ValueError("thrust, density, and area must be strictly positive")
    return math.sqrt(thrust / (2.0 * density * area))


def climb_induced_velocity(v_climb: float, v_hover: float) -> float:
    """Exact axial-climb induced velocity v_i = (sqrt(V_c^2 + 4 v_h^2) - V_c) / 2."""
    if v_climb < 0.0 or v_hover <= 0.0:
        raise ValueError("v_climb must be non-negative and v_hover strictly positive")
    return 0.5 * (math.sqrt(v_climb * v_climb + 4.0 * v_hover * v_hover) - v_climb)


def upward_suction_capture_radius(radius: float, v_climb: float, v_hover: float) -> float:
    """Exact incompressible upper-hemisphere streamtube capture radius R * sqrt(1 + v_i / V_c)."""
    if radius <= 0.0 or v_climb <= 0.0 or v_hover <= 0.0:
        raise ValueError("radius, v_climb, and v_hover must be strictly positive")
    vi = climb_induced_velocity(v_climb, v_hover)
    return radius * math.sqrt(1.0 + vi / v_climb)


def stokes_relaxation_state(
    v0: float, u_ambient: float, tau_s: float, t: float
) -> tuple[float, float]:
    """Return (v(t), integrated_slip_dx(t)) for a Stokes particle."""
    if tau_s <= 0.0 or t < 0.0:
        raise ValueError("tau_s must be positive and t non-negative")
    decay = math.exp(-t / tau_s)
    v_t = u_ambient + decay * (v0 - u_ambient)
    dx_t = tau_s * (1.0 - decay) * (v0 - u_ambient)
    return v_t, dx_t


def slipstream_lateral_deflection(u_r: float, duration: float, tau_s: float) -> float:
    """Exact radial deflection u_r * (T - tau_s * (1 - exp(-T / tau_s))) under radial outflow."""
    if u_r <= 0.0 or duration <= 0.0 or tau_s <= 0.0:
        raise ValueError("u_r, duration, and tau_s must be strictly positive")
    return u_r * (duration - tau_s * (1.0 - math.exp(-duration / tau_s)))


def bluff_body_streamline_radius(a: Fraction, r: Fraction, rho0_sq: Fraction) -> Fraction:
    """Exact deflected streamline squared radius rho^2 = rho0^2 / (1 - (a/r)^3) for r > a."""
    if a <= 0 or r <= a or rho0_sq <= 0:
        raise ValueError("must satisfy 0 < a < r and rho0_sq > 0")
    factor = 1 - (a / r) ** 3
    return rho0_sq / factor
