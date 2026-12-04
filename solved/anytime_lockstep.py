"""Exact rational and numerical oracles for lockstep grids, anytime stopping, and clamped scores."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def lockstep_snapped_time(compute_t: Fraction, tick_delta: Fraction) -> Fraction:
    """Return snapped lockstep grid time ceil(t / delta) * delta."""
    if compute_t < 0 or tick_delta <= 0:
        raise ValueError("compute_t >= 0 and tick_delta > 0 required")
    k = math.ceil(compute_t / tick_delta)
    return Fraction(k, 1) * tick_delta


def anytime_optimal_stop(q_max: float, lam: float, delay_cost: float) -> tuple[float, float]:
    """Return (t_star, u_star) maximizing Q_max*(1 - exp(-lam*t)) - L*t over t >= 0."""
    if q_max <= 0.0 or lam <= 0.0 or delay_cost <= 0.0:
        raise ValueError("q_max, lam, and delay_cost must be positive")
    if lam * q_max <= delay_cost:
        return 0.0, 0.0
    t_star = math.log(lam * q_max / delay_cost) / lam
    u_star = q_max * (1.0 - math.exp(-lam * t_star)) - delay_cost * t_star
    return t_star, u_star


def clamped_normalized_score(x: Fraction, floor_f: Fraction, ref_r: Fraction) -> Fraction:
    """Evaluate min(1, max(0, (x - f) / (r - f)))."""
    if ref_r <= floor_f:
        raise ValueError("ref_r must exceed floor_f")
    raw = (x - floor_f) / (ref_r - floor_f)
    return min(Fraction(1, 1), max(Fraction(0, 1), raw))


def proportional_time_allocation(
    weights: Sequence[Fraction], total_budget: Fraction
) -> list[Fraction]:
    """Return exact optimal proportional episode time allocation T * w_i / sum(w)."""
    if not weights or any(w <= 0 for w in weights) or total_budget <= 0:
        raise ValueError("positive weights and positive total_budget required")
    total_w = sum(weights, Fraction(0, 1))
    return [total_budget * w / total_w for w in weights]
