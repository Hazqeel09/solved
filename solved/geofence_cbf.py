"""Exact dynamic geofence standoff radius, discrete-time CBF invariance, and QP filter."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def minimum_standoff_radius(
    v_agent: Fraction,
    v_obstacle: Fraction,
    a_brake: Fraction,
    degradation: Fraction,
    delay: Fraction,
    loc_error: Fraction,
) -> Fraction:
    """Exact minimum standoff radius guaranteeing zero contact under adversarial obstacle motion."""
    if v_agent < 0 or v_obstacle < 0 or delay < 0 or loc_error < 0:
        raise ValueError("speeds, delay, and loc_error must be non-negative")
    if a_brake <= 0 or degradation <= 0 or degradation > 1:
        raise ValueError("must satisfy a_brake > 0 and degradation in (0, 1]")
    eff_brake = degradation * a_brake
    return (
        (v_agent * v_agent) / (2 * eff_brake)
        + v_agent * delay
        + v_obstacle * (delay + v_agent / eff_brake)
        + loc_error
    )


def discrete_cbf_lower_bound(h0: Fraction, alpha: Fraction, step: int) -> Fraction:
    """Exact discrete-time zeroing CBF floor (1 - alpha)^k * h0 for alpha in [0, 1]."""
    if step < 0:
        raise ValueError("step must be non-negative")
    if alpha < 0 or alpha > 1:
        raise ValueError("alpha must lie in [0, 1]")
    if h0 < 0:
        raise ValueError("h0 must be non-negative")
    return ((1 - alpha) ** step) * h0


def intersample_safety_margin(lipschitz_m: Fraction, dt: Fraction) -> Fraction:
    """Required sample-instant barrier floor M * dt / 2 guaranteeing inter-sample safety."""
    if lipschitz_m < 0 or dt <= 0:
        raise ValueError("lipschitz_m must be non-negative and dt positive")
    return (lipschitz_m * dt) / 2


def cbf_qp_safety_filter(
    a: Sequence[Fraction], b: Fraction, u_nom: Sequence[Fraction]
) -> list[Fraction]:
    """Closed-form minimum-norm CBF-QP projection onto {u : <a, u> + b >= 0}."""
    if not a or len(a) != len(u_nom):
        raise ValueError("a and u_nom must be non-empty of equal dimension")
    norm_sq = sum(ai * ai for ai in a)
    if norm_sq <= 0:
        raise ValueError("constraint normal a must be nonzero")
    g = sum(ai * ui for ai, ui in zip(a, u_nom, strict=True)) + b
    if g >= 0:
        return list(u_nom)
    step = g / norm_sq
    return [ui - step * ai for ai, ui in zip(a, u_nom, strict=True)]
