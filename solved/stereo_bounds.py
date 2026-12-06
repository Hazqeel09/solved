"""Exact rectified stereo triangulation, common-mode cancellation, and sub-pixel contrast bounds."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def stereo_depth_error_envelope(
    focal: Fraction, baseline: Fraction, disparity: Fraction, sigma_d: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (depth z, worst-case depth error bound, depth/lateral anisotropy z/b)."""
    if focal <= 0 or baseline <= 0 or disparity <= 0 or sigma_d < 0 or sigma_d >= disparity:
        raise ValueError("must satisfy f, b, d > 0 and 0 <= sigma_d < d")
    z = (focal * baseline) / disparity
    worst_err = (z * z * sigma_d) / (focal * baseline - z * sigma_d)
    anisotropy = z / baseline
    return z, worst_err, anisotropy


def common_mode_relative_bound(
    eps_s: Fraction,
    rot_err: Fraction,
    p1: Sequence[Fraction],
    p2: Sequence[Fraction],
    eta1: Sequence[Fraction],
    eta2: Sequence[Fraction],
) -> tuple[float, float]:
    """Return (||Delta p||, upper bound (|eps_s| + (1 + |eps_s|) c_R) ||Delta p|| + ||eta1 - eta2||)."""
    if len(p1) != len(p2) or len(eta1) != len(eta2) or len(p1) != len(eta1) or not p1:
        raise ValueError("all point and noise vectors must be non-empty of equal dimension")
    if rot_err < 0:
        raise ValueError("rot_err must be non-negative")
    dp_norm = math.sqrt(float(sum((a - b) ** 2 for a, b in zip(p1, p2, strict=True))))
    eta_norm = math.sqrt(float(sum((a - b) ** 2 for a, b in zip(eta1, eta2, strict=True))))
    coeff = float(abs(eps_s) + (1 + abs(eps_s)) * rot_err)
    return dp_norm, coeff * dp_norm + eta_norm


def subpixel_log_contrast_thresholds(eta: float, theta: float) -> tuple[float, float, bool]:
    """Return (min_bright_rho, max_dark_rho, dark_possible) for area fraction eta and threshold theta."""
    if not (0.0 < eta <= 1.0) or theta <= 0.0:
        raise ValueError("must satisfy 0 < eta <= 1 and theta > 0")
    min_bright_rho = 1.0 + (math.exp(theta) - 1.0) / eta
    dark_min_eta = 1.0 - math.exp(-theta)
    dark_possible = eta >= dark_min_eta
    max_dark_rho = 1.0 - dark_min_eta / eta if dark_possible else 0.0
    return min_bright_rho, max_dark_rho, dark_possible


def min_baseline_for_depth_box(
    z_max: Fraction, sigma_d: Fraction, focal: Fraction, eps_z: Fraction
) -> Fraction:
    """Exact minimum baseline z_max^2 * sigma_d / (f * eps_z)."""
    if z_max <= 0 or sigma_d <= 0 or focal <= 0 or eps_z <= 0:
        raise ValueError("z_max, sigma_d, focal, and eps_z must be positive")
    return (z_max * z_max * sigma_d) / (focal * eps_z)


def max_baseline_for_sweet_spot(
    d_max: Fraction, eps_z: Fraction, focal: Fraction, sigma_d: Fraction
) -> Fraction:
    """Exact maximum baseline d_max^2 * eps_z / (f * sigma_d) ensuring z_min <= z_max."""
    if d_max <= 0 or eps_z <= 0 or focal <= 0 or sigma_d <= 0:
        raise ValueError("d_max, eps_z, focal, and sigma_d must be positive")
    return (d_max * d_max * eps_z) / (focal * sigma_d)


def signed_depth_error(
    focal: Fraction, baseline: Fraction, disparity: Fraction, delta_d: Fraction
) -> Fraction:
    """Exact signed depth error f b / (d + delta_d) - f b / d (requires d + delta_d > 0)."""
    if focal <= 0 or baseline <= 0 or disparity <= 0 or disparity + delta_d <= 0:
        raise ValueError("require f, b, d > 0 and d + delta_d > 0")
    return focal * baseline / (disparity + delta_d) - focal * baseline / disparity


def worst_case_depth_error(
    focal: Fraction, baseline: Fraction, disparity: Fraction, sigma_d: Fraction
) -> Fraction:
    """Maximum of |signed_depth_error| over |delta_d| <= sigma_d; attained at delta_d = -sigma_d."""
    if sigma_d < 0 or sigma_d >= disparity:
        raise ValueError("require 0 <= sigma_d < d")
    return abs(signed_depth_error(focal, baseline, disparity, -sigma_d))


def exact_min_baseline(
    z_max: Fraction, sigma_d: Fraction, focal: Fraction, eps_z: Fraction
) -> Fraction:
    """Smallest b with worst-case |depth error| <= eps_z on every depth in (0, z_max].

    b = z_max sigma_d (z_max + eps_z) / (f eps_z) (exact, not first order).
    """
    if z_max <= 0 or sigma_d <= 0 or focal <= 0 or eps_z <= 0:
        raise ValueError("z_max, sigma_d, focal, and eps_z must be positive")
    return z_max * sigma_d * (z_max + eps_z) / (focal * eps_z)
