"""Oracles for acoustic startle horizons, the stealth race and dipole scaling."""

from __future__ import annotations

import math
from fractions import Fraction


def spherical_pressure(p0: Fraction, r0: Fraction, dist: Fraction) -> Fraction:
    """Evaluate spherical acoustic pressure p(r) = p0 * (r0 / r)."""
    if p0 <= 0 or r0 <= 0 or dist <= 0:
        raise ValueError("p0, r0, and dist must be positive")
    return p0 * (r0 / dist)


def startle_horizon(p0: Fraction, r0: Fraction, p_thresh: Fraction) -> Fraction:
    """Return exact acoustic startle horizon Rs = r0 * (p0 / p_thresh)."""
    if p0 <= 0 or r0 <= 0 or p_thresh <= 0:
        raise ValueError("p0, r0, and p_thresh must be positive")
    return r0 * (p0 / p_thresh)


def lateral_displacement(
    r_startle: Fraction, v_close: Fraction, t_react: Fraction, accel: Fraction
) -> Fraction:
    """Return post-reaction lateral displacement (1/2) a_e max(Rs/vc - tr, 0)^2."""
    if r_startle <= 0 or v_close <= 0 or t_react < 0 or accel <= 0:
        raise ValueError("require positive Rs, vc, accel and tr >= 0")
    window = r_startle / v_close - t_react
    if window <= 0:
        return Fraction(0, 1)
    return Fraction(1, 2) * accel * window * window


def dipole_power_ratio(speed_ratio: Fraction) -> Fraction:
    """Return exact aeroacoustic dipole power scaling alpha^6."""
    if speed_ratio <= 0:
        raise ValueError("speed_ratio must be positive")
    return speed_ratio**6


def critical_approach_speed(
    r_startle: Fraction, t_react: Fraction, accel: Fraction, threshold: Fraction
) -> float:
    """Critical approach speed Rs / (tr + sqrt(2 rho / ae)); the displacement exceeds the threshold iff v is below it."""
    if r_startle <= 0 or t_react < 0 or accel <= 0 or threshold <= 0:
        raise ValueError("require Rs, ae, rho > 0 and tr >= 0")

    return float(r_startle) / (float(t_react) + math.sqrt(2.0 * float(threshold) / float(accel)))


def dipole_average_power(k: float, omega: float, rho: float, c: float, steps: int = 20000) -> float:
    """Period-averaged compact-dipole power <Fdot^2>/(12 pi rho c^3) for F = k w^2 sin(w t).

    The force derivative is taken numerically (central difference of F itself) and averaged by
    midpoint quadrature over one period, independently of the closed form
    k^2 w^6 / (24 pi rho c^3). Non-certificate numerical oracle.
    """
    if omega <= 0 or rho <= 0 or c <= 0 or steps < 2:
        raise ValueError("omega, rho, c must be positive and steps >= 2")

    period = 2.0 * math.pi / omega
    h = period / steps

    def force(t: float) -> float:
        return k * omega * omega * math.sin(omega * t)

    acc = 0.0
    for i in range(steps):
        t = (i + 0.5) * h
        dt = period * 1e-5
        fdot = (force(t + dt) - force(t - dt)) / (2.0 * dt)
        acc += fdot * fdot
    return (acc * h / period) / (12.0 * math.pi * rho * c**3)


def power_conserving_pressure(p_ref: float, r_ref: float, r: float) -> float:
    """Pressure at ``r`` from constant radiated power 4 pi r^2 p^2 / (rho c): p r = const."""
    if p_ref <= 0 or r_ref <= 0 or r <= 0:
        raise ValueError("p_ref, r_ref and r must be positive")
    return p_ref * r_ref / r
