"""Exact rational and floating-point oracles for SASA probe inflation and glycan solid-angle shields."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def probe_area_inflation_factor(atom_radius: Fraction, probe_radius: Fraction) -> Fraction:
    """Exact Lee-Richards rolling-probe area ratio (1 + r_p / R)^2."""
    if atom_radius <= 0 or probe_radius <= 0:
        raise ValueError("atom_radius and probe_radius must be positive")
    return (1 + probe_radius / atom_radius) ** 2


def glycan_cone_solid_angle(half_angle_rad: float) -> tuple[float, float]:
    """Return (solid angle 2*pi*(1 - cos alpha), fractional sphere coverage (1 - cos alpha)/2)."""
    if not (0.0 < half_angle_rad < math.pi):
        raise ValueError("half_angle_rad must lie strictly in (0, pi)")
    frac = 0.5 * (1.0 - math.cos(half_angle_rad))
    return 4.0 * math.pi * frac, frac


def residual_unshielded_area_floor(
    total_area: Fraction, patch_areas: Sequence[Fraction]
) -> Fraction:
    """Union-bound minimum residual accessible area A_tot - sum A_i."""
    if total_area <= 0 or any(a < 0 for a in patch_areas):
        raise ValueError("require total_area > 0 and patch_areas >= 0")
    return total_area - sum(patch_areas, Fraction(0))


def cleft_probe_accessible(
    center_dist: Fraction, r1: Fraction, r2: Fraction, probe_radius: Fraction
) -> bool:
    """True iff spherical probe fits through cleft: R1 + R2 + 2 * r_p <= D."""
    if r1 <= 0 or r2 <= 0 or probe_radius <= 0 or center_dist < 0:
        raise ValueError("require positive radii and nonnegative distance")
    return r1 + r2 + 2 * probe_radius <= center_dist
