"""Exact rational and numerical oracles for noisy bisection and e-process sample walls."""

from __future__ import annotations

import math
from fractions import Fraction


def bisect_width_after_steps(width: Fraction, steps: int) -> Fraction:
    """Return exact search interval width W / 2^k after k deterministic bisection steps."""
    if width <= 0 or steps < 0:
        raise ValueError("width > 0 and steps >= 0 required")
    return width / Fraction(2**steps, 1)


def log_wealth_gap(u: float) -> float:
    """Return nonnegative Fan-Grama-Liu surplus ln(1 + u) - (u - u^2) for u >= -0.5."""
    if u < -0.5:
        raise ValueError("u must satisfy u >= -0.5")
    return math.log(1.0 + u) - (u - u * u)


def eprocess_min_samples(alpha: float, growth_rate: float) -> float:
    """Return exact e-process expected sample floor ln(1 / alpha) / growth_rate."""
    if not (0.0 < alpha < 1.0) or growth_rate <= 0.0:
        raise ValueError("require 0 < alpha < 1 and growth_rate > 0")
    return math.log(1.0 / alpha) / growth_rate


def bonferroni_e_threshold(alpha: Fraction, peeks: int) -> Fraction:
    """Return exact M-peek Bonferroni e-value rejection barrier M / alpha."""
    if alpha <= 0 or alpha >= 1 or peeks < 1:
        raise ValueError("require 0 < alpha < 1 and peeks >= 1")
    return Fraction(peeks, 1) / alpha
