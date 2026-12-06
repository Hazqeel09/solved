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


def band_size(num_rows: int, delta: int, row: int) -> int:
    """Number of rows y in [0, num_rows) with |y - row| <= delta (the epipolar band)."""
    if num_rows <= 0 or delta < 0 or not (0 <= row < num_rows):
        raise ValueError("require num_rows > 0, delta >= 0, 0 <= row < num_rows")
    return min(num_rows - 1, row + delta) - max(0, row - delta) + 1


def expected_ghosts(num_others: int, num_rows: int, delta: int, row: int) -> Fraction:
    """Expected number of ghost candidates: m independent uniform rows, band around `row`.

    Closed form m * |band| / H (linearity of expectation); see the enumeration oracle in the tests.
    """
    if num_others < 0:
        raise ValueError("num_others must be nonnegative")
    return Fraction(num_others * band_size(num_rows, delta, row), num_rows)


def no_ghost_probability(num_others: int, num_rows: int, delta: int, row: int) -> Fraction:
    """Exact probability that none of m independent uniform rows falls in the band."""
    if num_others < 0:
        raise ValueError("num_others must be nonnegative")
    size = band_size(num_rows, delta, row)
    return Fraction(num_rows - size, num_rows) ** num_others


def near_pair_count(num_rows: int, delta: int) -> int:
    """Number of ordered row pairs (a, b) in [0, H)^2 with |a - b| <= delta (closed form)."""
    if num_rows <= 0 or delta < 0:
        raise ValueError("require num_rows > 0 and delta >= 0")
    if delta >= num_rows:
        return num_rows * num_rows
    return (2 * delta + 1) * num_rows - delta * (delta + 1)


def expected_ghosts_averaged(num_others: int, num_rows: int, delta: int) -> Fraction:
    """Expected ghosts of a target whose own row is also uniform: m * N / H^2."""
    if num_others < 0:
        raise ValueError("num_others must be nonnegative")
    return Fraction(num_others * near_pair_count(num_rows, delta), num_rows * num_rows)


def third_view_reprojection_residual(
    focal: Fraction, baseline3: Fraction, depth: Fraction, depth_offset: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (exact third-view residual |f b3 / z - f b3 / (z + dz)|, universal lower bound)."""
    if focal <= 0 or baseline3 <= 0 or depth <= 0 or depth + depth_offset <= 0:
        raise ValueError("require f > 0, b3 > 0, z > 0, and z + dz > 0")
    exact = abs(focal * baseline3 / depth - focal * baseline3 / (depth + depth_offset))
    lb = focal * baseline3 * abs(depth_offset) / (depth * (depth + abs(depth_offset)))
    return exact, lb


def signed_orientation(
    p1: Sequence[Fraction], p2: Sequence[Fraction], p3: Sequence[Fraction]
) -> Fraction:
    """2D orientation cross product (p2 - p1) x (p3 - p1); positive for counter-clockwise."""
    if not (len(p1) == len(p2) == len(p3) == 2):
        raise ValueError("points must be 2D")
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])
