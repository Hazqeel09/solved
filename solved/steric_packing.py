"""Exact steric packing, clash repair displacement, Lennard-Jones, and Rankin bounds."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def radius_of_gyration_sq(points: Sequence[Sequence[Fraction]]) -> tuple[Fraction, Fraction]:
    """Compute exact R_g^2 from both centroid and pairwise distance definitions."""
    n = len(points)
    if n == 0:
        raise ValueError("points must be non-empty")
    dim = len(points[0])
    if any(len(p) != dim for p in points):
        raise ValueError("all points must have equal dimension")
    centroid = [sum(p[k] for p in points) / n for k in range(dim)]
    rg_centroid = sum(sum((p[k] - centroid[k]) ** 2 for k in range(dim)) for p in points) / n
    pair_sum = Fraction(0)
    for i in range(n):
        for j in range(n):
            pair_sum += sum((points[i][k] - points[j][k]) ** 2 for k in range(dim))
    rg_pairwise = pair_sum / (2 * n * n)
    return rg_centroid, rg_pairwise


def clash_free_rg_floor(n: int, d_min: Fraction) -> Fraction:
    """Exact universal lower bound ((n - 1) / (2 n)) * d_min^2 on R_g^2."""
    if n <= 0:
        raise ValueError("n must be positive")
    if d_min < 0:
        raise ValueError("d_min must be non-negative")
    return Fraction(n - 1, 2 * n) * d_min * d_min


def excluded_volume_radius_floor(n: int, dim: int, radius: float) -> float:
    """Excluded-volume lower bound r * (N^(1/d) - 1) on enclosing center-radius R."""
    if n <= 0 or dim <= 0 or radius <= 0.0:
        raise ValueError("n, dim, and radius must be positive")
    return radius * (n ** (1.0 / dim) - 1.0)


def lennard_jones_potential(eps: Fraction, sigma: Fraction, r: Fraction) -> Fraction:
    """Exact rational 12-6 Lennard-Jones potential 4*eps*((sigma/r)^12 - (sigma/r)^6)."""
    if eps <= 0 or sigma <= 0 or r <= 0:
        raise ValueError("eps, sigma, and r must be positive")
    u = (sigma / r) ** 6
    return 4 * eps * (u * u - u)


def clash_repair_min_sq_disp(delta: Fraction) -> Fraction:
    """Exact minimal squared displacement delta^2 / 2 to resolve an overlap delta > 0."""
    if delta <= 0:
        raise ValueError("delta must be positive")
    return (delta * delta) / 2


def spherical_cosine_ceiling(radius: Fraction, d_min: Fraction) -> Fraction:
    """Exact pairwise cosine ceiling 1 - d_min^2 / (2 R^2) for neighbors on sphere of radius R."""
    if radius <= 0 or d_min < 0:
        raise ValueError("radius must be positive and d_min non-negative")
    return 1 - (d_min * d_min) / (2 * radius * radius)


def rankin_packing_ceiling(alpha: Fraction) -> Fraction:
    """Exact Rankin packing ceiling 1 + 1/alpha for unit vectors with pairwise dot <= -alpha."""
    if alpha <= 0:
        raise ValueError("alpha must be positive")
    return 1 + Fraction(1, 1) / alpha


def lennard_jones_r_min(sigma: float) -> float:
    """Unique global minimizer r* = 2^(1/6) * sigma of the 12-6 Lennard-Jones potential."""
    if sigma <= 0.0:
        raise ValueError("sigma must be positive")
    return math.pow(2.0, 1.0 / 6.0) * sigma
