"""Exact rational and floating-point oracles for rigid marker identifiability and epipolar ghosts."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def pairwise_edge_lengths(points: Sequence[Sequence[float]]) -> list[float]:
    """Return sorted pairwise Euclidean edge lengths for a 3D marker constellation."""
    n = len(points)
    if n < 3:
        raise ValueError("constellation requires at least 3 points")
    lengths: list[float] = []
    for i in range(n):
        for j in range(i + 1, n):
            if len(points[i]) != 3 or len(points[j]) != 3:
                raise ValueError("each point must be 3D")
            d = math.dist(points[i], points[j])
            lengths.append(d)
    lengths.sort()
    return lengths


def min_edge_gap_identifiable(
    sorted_lengths: Sequence[Fraction], eps: Fraction
) -> tuple[Fraction, bool]:
    """Return (min adjacent gap Delta_min, strictly identifiable iff Delta_min > 4 * eps)."""
    if len(sorted_lengths) < 2 or eps < 0:
        raise ValueError("require at least 2 sorted lengths and eps >= 0")
    if any(sorted_lengths[i] > sorted_lengths[i + 1] for i in range(len(sorted_lengths) - 1)):
        raise ValueError("lengths must be sorted in nondecreasing order")
    delta_min = min(
        sorted_lengths[i + 1] - sorted_lengths[i] for i in range(len(sorted_lengths) - 1)
    )
    return delta_min, delta_min > 4 * eps


def altitude_orientation_safe(altitude: Fraction, eps: Fraction) -> bool:
    """Return True iff 2 * eps < altitude (strict signed-orientation preservation)."""
    if altitude <= 0 or eps < 0:
        raise ValueError("require altitude > 0 and eps >= 0")
    return 2 * eps < altitude


def epipolar_ghost_expectation(
    num_targets: int, image_height: Fraction, delta_y: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (per-target expected ghosts, total expected ghost pairs) in rectified stereo."""
    if num_targets < 1 or image_height <= 0 or delta_y <= 0:
        raise ValueError("require num_targets >= 1, image_height > 0, delta_y > 0")
    prob = min(Fraction(1), 2 * delta_y / image_height)
    per_target = Fraction(num_targets - 1) * prob
    total = Fraction(num_targets) * per_target
    return per_target, total


def third_view_reprojection_residual(
    focal: Fraction, baseline3: Fraction, depth: Fraction, depth_offset: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (exact third-view residual |f b3 / z - f b3 / (z + dz)|, universal lower bound)."""
    if focal <= 0 or baseline3 <= 0 or depth <= 0 or depth + depth_offset <= 0:
        raise ValueError("require f > 0, b3 > 0, z > 0, and z + dz > 0")
    exact = abs(focal * baseline3 / depth - focal * baseline3 / (depth + depth_offset))
    lb = focal * baseline3 * abs(depth_offset) / (depth * (depth + abs(depth_offset)))
    return exact, lb
