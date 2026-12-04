"""Exact rational oracles for acoustic startle horizons and dipole scaling."""

from __future__ import annotations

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


def evasive_displacement(
    r_startle: Fraction, v_close: Fraction, t_react: Fraction, accel: Fraction
) -> Fraction:
    """Return exact post-startle evasive displacement (1/2) a_e max(Rs/vc - tr, 0)^2."""
    if r_startle <= 0 or v_close <= 0 or t_react <= 0 or accel <= 0:
        raise ValueError("all parameters must be positive")
    window = r_startle / v_close - t_react
    if window <= 0:
        return Fraction(0, 1)
    return Fraction(1, 2) * accel * window * window


def dipole_power_ratio(speed_ratio: Fraction) -> Fraction:
    """Return exact aeroacoustic dipole power scaling alpha^6."""
    if speed_ratio <= 0:
        raise ValueError("speed_ratio must be positive")
    return speed_ratio**6
