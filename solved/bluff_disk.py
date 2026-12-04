"""Exact rational and numerical oracles for bluff-body drag and finite-disk inflow."""

from __future__ import annotations

import math
from fractions import Fraction


def newtonian_terminal_velocity(
    mass: float, grav: float, rho: float, cd: float, area: float
) -> float:
    """Return quadratic-drag terminal speed sqrt(2 m g / (rho Cd A))."""
    if min(mass, grav, rho, cd, area) <= 0.0:
        raise ValueError("all physical parameters must be positive")
    return math.sqrt(2.0 * mass * grav / (rho * cd * area))


def finite_disk_axial_decay(radius: float, height: float) -> tuple[float, float, float]:
    """Return (lower_envelope, exact_decay, upper_envelope) for 1 - z / sqrt(R^2 + z^2)."""
    if radius <= 0.0 or height < 0.0:
        raise ValueError("radius > 0 and height >= 0 required")
    exact = 1.0 - height / math.sqrt(radius * radius + height * height)
    if height == 0.0:
        return 0.5, exact, math.inf
    lo = (radius * radius) / (2.0 * (radius * radius + height * height))
    hi = (radius * radius) / (2.0 * height * height)
    return lo, exact, hi


def stokes_newton_crossover_re(cd: Fraction) -> Fraction:
    """Return exact crossover Reynolds number Re_c = 24 / Cd."""
    if cd <= 0:
        raise ValueError("cd must be positive")
    return Fraction(24, 1) / cd


def tilted_duct_aperture(area0: float, tilt_rad: float) -> float:
    """Return projected duct aperture A0 * cos(tilt_rad) for tilt in [0, pi/2]."""
    if area0 <= 0.0 or not (0.0 <= tilt_rad <= math.pi / 2.0):
        raise ValueError("area0 > 0 and tilt_rad in [0, pi/2] required")
    return area0 * math.cos(tilt_rad)
