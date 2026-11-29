"""Measurement cost bounds for classifying a cohort against a threshold.

Companion to ``results/cohort-classification-cost/PROOF.md``.
"""

from __future__ import annotations

import math


def _positive(name: str, value: float) -> float:
    value = float(value)
    if value <= 0.0:
        raise ValueError(f"{name} must be positive, got {value}")
    return value


def _check_cohort(n_designs: int, delta: float) -> tuple[int, float]:
    n = int(n_designs)
    if n < 1:
        raise ValueError(f"n_designs must be at least 1, got {n}")
    d = float(delta)
    if not 0.0 < d < 1.0:
        raise ValueError(f"delta must lie in (0, 1), got {d}")
    if 2.0 * d / n >= 1.0:
        raise ValueError("delta is too large relative to the cohort for the bound to apply")
    return n, d


def per_design_necessary(sigma: float, gap: float, delta_i: float) -> float:
    """Measurements a single design needs to separate the hypotheses at error delta_i."""
    s = _positive("sigma", sigma)
    g = _positive("gap", gap)
    d = float(delta_i)
    if not 0.0 < d < 0.5:
        raise ValueError(f"delta_i must lie in (0, 0.5), got {d}")
    return 4.0 * s * s * (1.0 - 2.0 * d) ** 2 / (g * g)


def necessary_measurements(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    """Theorem 1: lower bound on total measurements for exhaustive classification."""
    n, d = _check_cohort(n_designs, delta)
    return n * per_design_necessary(sigma, gap, d / n)


def sufficient_measurements(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    """Theorem 2: total measurements used by the equal-allocation midpoint rule."""
    n, d = _check_cohort(n_designs, delta)
    s = _positive("sigma", sigma)
    g = _positive("gap", gap)
    return 8.0 * n * s * s / (g * g) * math.log(2.0 * n / d)


def per_design_sufficient(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    return sufficient_measurements(n_designs, sigma, gap, delta) / int(n_designs)


def bound_ratio(n_designs: int, delta: float) -> float:
    """sufficient / necessary, which is Theta(log(N/delta))."""
    n, d = _check_cohort(n_designs, delta)
    return 2.0 * math.log(2.0 * n / d) / (1.0 - 2.0 * d / n) ** 2
