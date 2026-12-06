"""Rate-limited tilt reach (exact for linear lateral law) and elementary thrust-vectoring lemmas."""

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
    """Return (2*theta/omega_max, (1/2) a_e ((tau + s)^2 - tau^2)) with s = 2*theta/omega_max a definition."""
    if theta <= 0 or omega_max <= 0 or tau < 0 or a_evade <= 0:
        raise ValueError("require theta > 0, omega_max > 0, tau >= 0, a_evade > 0")
    tau_slew = 2 * theta / omega_max
    delta_miss = Fraction(1, 2) * a_evade * ((tau + tau_slew) ** 2 - tau**2)
    return tau_slew, delta_miss


def required_hover_sprint_twr(g: float, a_xy: float) -> float:
    """The value sqrt(1 + (a_xy / g)^2): a necessary thrust-to-weight bound for level flight with lateral acceleration a_xy."""
    if g <= 0.0 or a_xy < 0.0:
        raise ValueError("require g > 0 and a_xy >= 0")
    return math.hypot(1.0, a_xy / g)


def ceiling_suction_ratio(
    c_suct: Fraction, clearance: Fraction, rotor_radius: Fraction
) -> Fraction:
    """Assumed image-sink suction model s = c_suct / (1 + (z_c / R)^2) (a hypothesis, no source)."""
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


# ---------------------------------------------------------------------------
# Rate-limited tilt reach (PROOF.md Results 1-3). Lateral law x'' = phi(theta(t)),
# theta(0) = theta0, |theta| <= c, |theta'| <= omega.  phi = identity below (exact rationals).
# ---------------------------------------------------------------------------


def _check_tilt(theta0: Fraction, omega: Fraction, c: Fraction, tau: Fraction) -> None:
    if omega < 0 or tau < 0 or c < 0 or abs(theta0) > c:
        raise ValueError("require omega >= 0, tau >= 0, c >= 0, |theta0| <= c")


def tilt_hi_displacement_linear(
    theta0: Fraction, omega: Fraction, c: Fraction, tau: Fraction
) -> Fraction:
    """Integral_0^tau (tau - s) min(theta0 + omega s, c) ds: the largest lateral displacement
    from free flight when phi is the identity (fastest-increase tilt history)."""
    _check_tilt(theta0, omega, c, tau)
    t1 = (c - theta0) / omega if omega > 0 else None
    if t1 is None or tau <= t1:
        return theta0 * tau**2 / 2 + omega * tau**3 / 6
    first = theta0 * (tau * t1 - t1**2 / 2) + omega * (tau * t1**2 / 2 - t1**3 / 3)
    return first + c * (tau - t1) ** 2 / 2


def tilt_lo_displacement_linear(
    theta0: Fraction, omega: Fraction, c: Fraction, tau: Fraction
) -> Fraction:
    """Smallest lateral displacement from free flight (phi = identity, odd): -hi(-theta0)."""
    return -tilt_hi_displacement_linear(-theta0, omega, c, tau)


def tilt_blind_miss_floor_linear(
    theta0: Fraction, omega: Fraction, c: Fraction, tau: Fraction
) -> Fraction:
    """Half-width (Xhi - Xlo)/2 of the reach interval: the minimum over committed positions of
    the worst-case lateral miss (phi = identity)."""
    hi = tilt_hi_displacement_linear(theta0, omega, c, tau)
    lo = tilt_lo_displacement_linear(theta0, omega, c, tau)
    return (hi - lo) / 2


def tilt_hi_displacement_gtan(
    g: float, theta0: float, omega: float, c: float, tau: float, n: int = 4000
) -> float:
    """Float sanity value (composite Simpson, NOT a certificate) of
    integral_0^tau (tau - s) g tan(min(theta0 + omega s, c)) ds."""
    if g < 0 or omega < 0 or tau < 0 or not (0.0 <= abs(theta0) <= c < math.pi / 2) or n < 2:
        raise ValueError("require g, omega, tau >= 0, |theta0| <= c < pi/2, n >= 2")
    n += n % 2
    h = tau / n

    def f(s: float) -> float:
        return (tau - s) * g * math.tan(min(theta0 + omega * s, c))

    total = f(0.0) + f(tau)
    for i in range(1, n):
        total += (4 if i % 2 else 2) * f(i * h)
    return total * h / 3
