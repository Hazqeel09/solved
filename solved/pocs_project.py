"""Exact rational oracles for POCS alternating projections, Friedrichs contraction, and relaxation."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def fejer_projection_margin(
    x: Sequence[Fraction], p: Sequence[Fraction], y: Sequence[Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (||p - y||^2, ||x - p||^2, ||x - y||^2) for a convex projection step."""
    if not (len(x) == len(p) == len(y) and len(x) > 0):
        raise ValueError("x, p, y must be non-empty vectors of equal length")
    d_py = sum(((a - b) ** 2 for a, b in zip(p, y, strict=True)), Fraction(0))
    d_xp = sum(((a - b) ** 2 for a, b in zip(x, p, strict=True)), Fraction(0))
    d_xy = sum(((a - b) ** 2 for a, b in zip(x, y, strict=True)), Fraction(0))
    return d_py, d_xp, d_xy


def friedrichs_contraction_factor(cos_angle: Fraction, steps: int) -> Fraction:
    """Exact two-subspace alternating projection factor c^(2 * steps)."""
    if not (0 <= cos_angle < 1) or steps < 0:
        raise ValueError("require 0 <= cos_angle < 1 and steps >= 0")
    return cos_angle ** (2 * steps)


def relaxed_descent_coefficient(omega: Fraction) -> Fraction:
    """Exact relaxed projection descent coefficient omega * (2 - omega) for omega in (0, 2)."""
    if not (0 < omega < 2):
        raise ValueError("omega must lie strictly in (0, 2)")
    return omega * (2 - omega)
