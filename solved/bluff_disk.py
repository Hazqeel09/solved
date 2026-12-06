"""Quadratic-drag fall, source-disc axial inflow, drag crossover, tilted aperture.

Numerical evaluators for ``formal/Formal/Physics/BluffDisk.lean`` (entry
``bluff-drag-finite-disk-inflow``).  Floating-point results are not certificates.
"""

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


def quadratic_drag_fall_velocity(
    mass: float, grav: float, rho: float, cd: float, area: float, t: float
) -> float:
    """Solution v(t) = v_t (1 - q)/(1 + q), q = exp(-2 g t / v_t), of v' = g - rho Cd A v^2/(2m)."""
    if t < 0.0:
        raise ValueError("t must be non-negative")
    vt = newtonian_terminal_velocity(mass, grav, rho, cd, area)
    q = math.exp(-2.0 * grav * t / vt)
    return vt * (1.0 - q) / (1.0 + q)


def source_disc_axis_profile(radius: float, height: float) -> float:
    """Return f(R, z) = 1 - z / sqrt(R^2 + z^2) (z >= 0), the integral of the source kernel."""
    if radius <= 0.0 or height < 0.0:
        raise ValueError("radius > 0 and height >= 0 required")
    return 1.0 - height / math.sqrt(radius * radius + height * height)


def finite_disk_axial_decay(radius: float, height: float) -> tuple[float, float, float]:
    """Return (lower_envelope, decay, upper_envelope) for 1 - z / sqrt(R^2 + z^2)."""
    exact = source_disc_axis_profile(radius, height)
    if height == 0.0:
        return 0.5, exact, math.inf
    lo = (radius * radius) / (2.0 * (radius * radius + height * height))
    hi = (radius * radius) / (2.0 * height * height)
    return lo, exact, hi


def drag_force_ratio_exceeds_stokes(re: Fraction, cd: Fraction) -> int:
    """Sign of (Newton drag - Stokes drag): +1 iff Re > 24/Cd, 0 iff equal, -1 otherwise."""
    if re <= 0 or cd <= 0:
        raise ValueError("re and cd must be positive")
    crossover = stokes_newton_crossover_re(cd)
    return (re > crossover) - (re < crossover)


def stokes_newton_crossover_re(cd: Fraction) -> Fraction:
    """Return the crossover Reynolds number Re_c = 24 / Cd."""
    if cd <= 0:
        raise ValueError("cd must be positive")
    return Fraction(24, 1) / cd


def tilted_duct_aperture(area0: float, tilt_rad: float) -> float:
    """Return projected duct aperture A0 * cos(tilt_rad) for tilt in [0, pi/2]."""
    if area0 <= 0.0 or not (0.0 <= tilt_rad <= math.pi / 2.0):
        raise ValueError("area0 > 0 and tilt_rad in [0, pi/2] required")
    return area0 * math.cos(tilt_rad)
