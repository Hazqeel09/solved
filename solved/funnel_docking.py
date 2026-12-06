"""Oracles for conical funnel docking: exact Fraction functions for the capture region (Part II),
and float functions for Results 1-5 that are explicit non-certificate sanity checks."""

from __future__ import annotations

import math
from fractions import Fraction


def funnel_sliding_margin(beta: float, mu: float) -> tuple[float, bool]:
    """Float sanity check (not a certificate): (cos(beta) - mu*sin(beta), margin > 0)."""
    if not (0.0 < beta < math.pi / 2.0) or mu <= 0.0:
        raise ValueError("require 0 < beta < pi / 2 and mu > 0")
    margin = math.cos(beta) - mu * math.sin(beta)
    return margin, margin > 0.0


def ballistic_drop_capture(
    g: float, h_drop: float, v_z: float, v_r: float, e_r: float, r_eff: float
) -> tuple[float, float, bool]:
    """Float sanity check (not a certificate): (free-fall time, landing radial offset, <= r_eff)."""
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


# ---------------------------------------------------------------------------
# Part II: capture region of a conical funnel wall (exact, Fraction arithmetic).
# Contact model: point mass sliding on a straight wall, constant down-slope
# acceleration a while sliding, rests if speed reaches zero with a <= 0.
# ---------------------------------------------------------------------------


def reaches_throat(v0: Fraction, a: Fraction, length: Fraction) -> bool:
    """Closed-form criterion (Lean `reaches_throat_iff`): (v0 > 0 or a > 0) and v0^2 + 2 a L >= 0."""
    if v0 < 0 or length <= 0:
        raise ValueError("require v0 >= 0 and length > 0")
    return (v0 > 0 or a > 0) and v0 * v0 + 2 * a * length >= 0


def reaches_throat_bruteforce(v0: Fraction, a: Fraction, length: Fraction, grid: int) -> bool:
    """Independent oracle: evaluate the sliding position on a rational time grid.

    The motion runs until the speed would become negative (the mass then rests) so the largest
    position reached is the maximum of v0 t + a t^2/2 over t in [0, t_stop] (t_stop = v0/|a| if a < 0,
    otherwise a long horizon).  Reaching L means this maximum is at least L.
    """
    if grid < 1:
        raise ValueError("grid must be positive")
    if a < 0:
        t_stop = v0 / (-a)
    elif v0 > 0:
        t_stop = length / v0  # position >= v0 t, so L is reached by then
    elif a > 0:
        t_stop = 2 * length / a + 1  # a t^2/2 >= a t/2 >= L for t >= 1
    else:
        t_stop = Fraction(1)  # v0 = 0 and a = 0: never moves
    best = Fraction(0)
    for i in range(grid + 1):
        t = t_stop * i / grid
        pos = v0 * t + a * t * t / 2
        if pos > best:
            best = pos
    return best >= length


def funnel_capture_radius(g: Fraction, cot_beta: Fraction, mu: Fraction, v0: Fraction) -> Fraction:
    """Largest captured rim offset r - r_t when cot(beta) < mu: v0^2 / (2 g (mu - cot beta))."""
    if g <= 0 or v0 <= 0 or not cot_beta < mu:
        raise ValueError("require g > 0, v0 > 0 and cot_beta < mu")
    return v0 * v0 / (2 * g * (mu - cot_beta))
