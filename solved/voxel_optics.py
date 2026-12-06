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


# --- interval-arithmetic oracles for the superposed-beam results ------------------------------

from mpmath import iv  # noqa: E402  (kept next to its users)

from .mpmath_scope import iv_workdps  # noqa: E402


def beam_w2(w0: Fraction, zr: Fraction, z: Fraction) -> Fraction:
    """w(z)^2 = w0^2 (1 + (z/zR)^2), exact."""
    if w0 <= 0 or zr <= 0:
        raise ValueError("w0 and zr must be positive")
    return w0 * w0 * (1 + (z / zr) ** 2)


def _q(x: Fraction):  # exact rational as an interval
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


@iv_workdps(40)
def beam_fluence_iv(power: Fraction, w0: Fraction, zr: Fraction, z: Fraction, rho2: Fraction):
    """Interval enclosing (2P/(pi w^2)) exp(-2 rho2 / w^2); `rho2` is the squared axis distance."""
    if power <= 0 or rho2 < 0:
        raise ValueError("power must be positive and rho2 nonnegative")
    w2 = beam_w2(w0, zr, z)
    return 2 * _q(power) / (iv.pi * _q(w2)) * iv.exp(-2 * _q(rho2) / _q(w2))


@iv_workdps(40)
def total_fluence_iv(
    power: Fraction,
    w0: Fraction,
    zr: Fraction,
    directions: Sequence[Sequence[Fraction]],
    r: Sequence[Fraction],
):
    """Interval enclosure of the incoherent sum over beams with unit `directions` through 0."""
    r2 = sum((x * x for x in r), Fraction(0))
    total = iv.mpf(0)
    for u in directions:
        if sum((x * x for x in u), Fraction(0)) != 1 or len(u) != len(r):
            raise ValueError("directions must be exact unit vectors of the dimension of r")
        z = sum((a * b for a, b in zip(r, u)), Fraction(0))
        total += beam_fluence_iv(power, w0, zr, z, r2 - z * z)
    return total


def contrast_constant(w0: Fraction, zr: Fraction) -> Fraction:
    """c = min(1/zR^2, 2/w0^2) in F(r) <= F(0) / (1 + c |r|^2)."""
    if w0 <= 0 or zr <= 0:
        raise ValueError("w0 and zr must be positive")
    return min(1 / (zr * zr), 2 / (w0 * w0))


def jitter_mean_retention_2d(s: Fraction, w: Fraction) -> Fraction:
    """Exact mean on-axis retention 1 / (1 + 4 s^2 / w^2) under isotropic Gaussian jitter."""
    if s <= 0 or w <= 0:
        raise ValueError("s and w must be positive")
    return 1 / (1 + 4 * s * s / (w * w))
