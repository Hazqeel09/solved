"""Actuator-disc inflow, streamtube capture, Stokes particle response, vortex-cylinder axis flow.

Floating-point helpers for the quantities proved in ``formal/Formal/Physics/RotorInflow.lean``
(entry ``rotor-inflow-capture-barriers``).  These are numerical evaluators, not certificates.
Exact Fraction arithmetic is used where the quantity is rational.
"""

from __future__ import annotations

import math
from fractions import Fraction


def hover_induced_velocity(thrust: float, density: float, area: float) -> float:
    """Rankine-Froude hover induced velocity v_h = sqrt(T / (2 rho A))."""
    if thrust <= 0.0 or density <= 0.0 or area <= 0.0:
        raise ValueError("thrust, density, and area must be strictly positive")
    return math.sqrt(thrust / (2.0 * density * area))


def climb_induced_velocity(v_climb: float, v_hover: float) -> float:
    """Positive root of v_i (v_i + V_c) = v_h^2: (sqrt(V_c^2 + 4 v_h^2) - V_c) / 2."""
    if v_climb < 0.0 or v_hover <= 0.0:
        raise ValueError("v_climb must be non-negative and v_hover strictly positive")
    return 0.5 * (math.sqrt(v_climb * v_climb + 4.0 * v_hover * v_hover) - v_climb)


def actuator_disc_residuals(
    rho: float, area: float, thrust: float, v_climb: float, vi: float, w: float, area_wake: float
) -> tuple[float, float, float]:
    """Residuals of the mass, momentum and energy equations of the actuator-disc model.

    mass:     rho A (Vc + vi) - rho Aw (Vc + w)
    momentum: T - rho A (Vc + vi) w
    energy:   T (Vc + vi) - (1/2) rho A (Vc + vi) ((Vc + w)^2 - Vc^2)
    """
    mdot = rho * area * (v_climb + vi)
    return (
        mdot - rho * area_wake * (v_climb + w),
        thrust - mdot * w,
        thrust * (v_climb + vi) - 0.5 * mdot * ((v_climb + w) ** 2 - v_climb**2),
    )


def actuator_disc_solution(
    rho: float, area: float, thrust: float, v_climb: float
) -> tuple[float, float, float, float]:
    """Return (v_h, v_i, w, A_w) with w = 2 v_i and A_w = A (Vc + v_i) / (Vc + 2 v_i)."""
    if rho <= 0.0 or area <= 0.0 or thrust <= 0.0 or v_climb < 0.0:
        raise ValueError("rho, area, thrust > 0 and v_climb >= 0 required")
    vh = hover_induced_velocity(thrust, rho, area)
    vi = climb_induced_velocity(v_climb, vh)
    return vh, vi, 2.0 * vi, area * (v_climb + vi) / (v_climb + 2.0 * vi)


def upward_suction_capture_radius(radius: float, v_climb: float, v_hover: float) -> float:
    """Streamtube capture radius R sqrt(1 + v_i / V_c), from rc^2 Vc = R^2 (Vc + vi)."""
    if radius <= 0.0 or v_climb <= 0.0 or v_hover <= 0.0:
        raise ValueError("radius, v_climb, and v_hover must be strictly positive")
    vi = climb_induced_velocity(v_climb, v_hover)
    return radius * math.sqrt(1.0 + vi / v_climb)


def stokes_relaxation_state(
    v0: float, u_ambient: float, tau_s: float, t: float
) -> tuple[float, float]:
    """Return (v(t), x(t) - x(0) - u t) for v' = (u - v) / tau in constant flow."""
    if tau_s <= 0.0 or t < 0.0:
        raise ValueError("tau_s must be positive and t non-negative")
    decay = math.exp(-t / tau_s)
    return u_ambient + decay * (v0 - u_ambient), tau_s * (1.0 - decay) * (v0 - u_ambient)


def stokes_ramp_slip(v0: float, u0: float, a: float, tau_s: float, t: float) -> float:
    """Slip v(t) - (u0 + a t) for v' = (u0 + a t - v)/tau: -(a tau) + e^{-t/tau}(v0 - u0 + a tau)."""
    if tau_s <= 0.0 or t < 0.0:
        raise ValueError("tau_s must be positive and t non-negative")
    return -(a * tau_s) + math.exp(-t / tau_s) * (v0 - u0 + a * tau_s)


def slipstream_lateral_deflection(u_r: float, duration: float, tau_s: float) -> float:
    """x(T) = u_r (T - tau (1 - exp(-T/tau))) for a particle at rest in constant radial outflow."""
    if u_r <= 0.0 or duration <= 0.0 or tau_s <= 0.0:
        raise ValueError("u_r, duration, and tau_s must be strictly positive")
    return u_r * (duration - tau_s * (1.0 - math.exp(-duration / tau_s)))


def vortex_cylinder_axis_velocity(gamma: float, radius: float, z: float) -> float:
    """On-axis velocity (gamma/2)(1 + z / sqrt(R^2 + z^2)); z is downstream of the disc plane."""
    if radius <= 0.0:
        raise ValueError("radius must be positive")
    return 0.5 * gamma * (1.0 + z / math.sqrt(radius * radius + z * z))


def bluff_body_streamline_radius(a: Fraction, r: Fraction, rho0_sq: Fraction) -> Fraction:
    """Streamline radius squared rho^2 = rho0^2 / (1 - (a/r)^3) from psi conservation (r > a)."""
    if a <= 0 or r <= a or rho0_sq <= 0:
        raise ValueError("must satisfy 0 < a < r and rho0_sq > 0")
    return rho0_sq / (1 - (a / r) ** 3)
