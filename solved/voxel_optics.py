"""Exact multi-beam converging Gaussian optics, voxel contrast, and pointing-jitter bounds."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def rayleigh_range(waist_w0: float, wavelength: float) -> float:
    """Gaussian beam Rayleigh range z_R = pi * w0^2 / wavelength."""
    if waist_w0 <= 0.0 or wavelength <= 0.0:
        raise ValueError("waist_w0 and wavelength must be strictly positive")
    return math.pi * waist_w0 * waist_w0 / wavelength


def gaussian_axial_irradiance(power: float, waist_w0: float, wavelength: float, z: float) -> float:
    """Exact on-axis Gaussian irradiance I_0(z) = (2 P / (pi w0^2)) / (1 + (z / z_R)^2)."""
    if power <= 0.0:
        raise ValueError("power must be strictly positive")
    z_r = rayleigh_range(waist_w0, wavelength)
    i0 = 2.0 * power / (math.pi * waist_w0 * waist_w0)
    return i0 / (1.0 + (z / z_r) ** 2)


def multibeam_contrast_ratio(num_beams: Fraction, z: Fraction, z_r: Fraction) -> Fraction:
    """Exact focal-to-single-beam off-focus fluence contrast M * (1 + (z / z_R)^2)."""
    if num_beams < 1 or z_r <= 0:
        raise ValueError("must satisfy num_beams >= 1 and z_r > 0")
    return num_beams * (1 + (z / z_r) ** 2)


def beam_separation_distance(
    waist_w0: Fraction, focal_range: Fraction, aperture: Fraction
) -> Fraction:
    """Exact axial clearance |z| = 2 * w0 * L / D where opposite beams separate by 2 * w0."""
    if waist_w0 <= 0 or focal_range <= 0 or aperture <= 0:
        raise ValueError("waist_w0, focal_range, and aperture must be strictly positive")
    return (2 * waist_w0 * focal_range) / aperture


def pointing_jitter_fluence(phi0: float, spot_w: float, offsets: Sequence[float]) -> float:
    """Total focal fluence sum_m phi0 * exp(-2 * delta_m^2 / w^2)."""
    if phi0 <= 0.0 or spot_w <= 0.0 or not offsets:
        raise ValueError("phi0, spot_w must be positive and offsets non-empty")
    return sum(phi0 * math.exp(-2.0 * (d * d) / (spot_w * spot_w)) for d in offsets)


def max_pointing_offset_for_retention(spot_w: float, retention_eta: float) -> float:
    """Exact pointing tolerance w * sqrt(-ln(eta) / 2) retaining fraction >= eta."""
    if spot_w <= 0.0 or not (0.0 < retention_eta < 1.0):
        raise ValueError("spot_w must be positive and retention_eta in (0, 1)")
    return spot_w * math.sqrt(-math.log(retention_eta) / 2.0)
