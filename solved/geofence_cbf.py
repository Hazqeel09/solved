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


# ---------------------------------------------------------------------------
# Part II: system-level discrete-time CBF, derived standoff kinematics,
# sampling margin, and QP filter properties (all exact, Fraction arithmetic).
# ---------------------------------------------------------------------------


def integrator_admissible_next_values(x: Fraction, alpha: Fraction) -> tuple[Fraction, Fraction]:
    """Range [lo, +inf) of x + u over inputs satisfying (1 - alpha) x <= x + u for h(x) = x.

    Returns (lo, lo): the lowest next barrier value (1 - alpha) x, attained by u = -alpha x.
    """
    if x < 0:
        raise ValueError("x must be non-negative (inside the safe set)")
    lo = (1 - alpha) * x
    return lo, lo


def integrator_one_step_safe(alpha: Fraction, x: Fraction) -> bool:
    """True iff every CBF-admissible input keeps x + u >= 0 (worst case u = -alpha x)."""
    lo, _ = integrator_admissible_next_values(x, alpha)
    return lo >= 0


def simulate_worst_case_cbf(x0: Fraction, alpha: Fraction, steps: int) -> list[Fraction]:
    """Exact trajectory of x+ = x + u with the lowest admissible input u = -alpha x each step."""
    if steps < 0:
        raise ValueError("steps must be non-negative")
    traj = [x0]
    for _ in range(steps):
        traj.append(traj[-1] + (-alpha * traj[-1]))
    return traj


def agent_position(v_agent: Fraction, decel: Fraction, delay: Fraction, t: Fraction) -> Fraction:
    """Position at time t of an agent cruising for `delay`, then braking at constant `decel`."""
    if v_agent < 0 or decel <= 0 or delay < 0 or t < 0:
        raise ValueError("require v_agent >= 0, decel > 0, delay >= 0, t >= 0")
    if t <= delay:
        return v_agent * t
    s = t - delay
    return v_agent * delay + v_agent * s - decel * s * s / 2


def stopping_time(v_agent: Fraction, decel: Fraction, delay: Fraction) -> Fraction:
    """Time at which the braking agent comes to rest."""
    if v_agent < 0 or decel <= 0 or delay < 0:
        raise ValueError("require v_agent >= 0, decel > 0, delay >= 0")
    return delay + v_agent / decel


def worst_case_min_clearance(
    d: Fraction,
    v_agent: Fraction,
    v_obstacle: Fraction,
    a_brake: Fraction,
    degradation: Fraction,
    delay: Fraction,
    loc_error: Fraction,
    grid: int,
) -> Fraction:
    """Minimum over a rational time grid on [0, T] (including T) of the clearance
    d - agent_position - (v_obstacle t + loc_error) against the worst-case obstacle."""
    if grid < 1:
        raise ValueError("grid must be positive")
    decel = degradation * a_brake
    horizon = stopping_time(v_agent, decel, delay)
    best = None
    for i in range(grid + 1):
        t = horizon * i / grid
        gap = d - agent_position(v_agent, decel, delay, t) - (v_obstacle * t + loc_error)
        best = gap if best is None or gap < best else best
    assert best is not None
    return best


def sampled_data_margin_safe(
    samples: Sequence[Fraction], lipschitz_m: Fraction, dt: Fraction
) -> bool:
    """Sufficient condition for continuous safety on [t0, t0 + (len-1) dt]:
    every sample is at least M dt / 2."""
    margin = intersample_safety_margin(lipschitz_m, dt)
    return all(s >= margin for s in samples)


def tent_barrier(
    lipschitz_m: Fraction, t0: Fraction, dt: Fraction, margin: Fraction, t: Fraction
) -> Fraction:
    """The extremal M-Lipschitz barrier M |t - (t0 + dt/2)| - (M dt / 2 - margin)."""
    return lipschitz_m * abs(t - (t0 + dt / 2)) - (lipschitz_m * dt / 2 - margin)


def cbf_qp_optimal_value_sq(
    a: Sequence[Fraction], b: Fraction, u_nom: Sequence[Fraction]
) -> Fraction:
    """Squared distance from u_nom to the half-space {<a,u> + b >= 0}."""
    norm_sq = sum(ai * ai for ai in a)
    if norm_sq <= 0:
        raise ValueError("constraint normal a must be nonzero")
    g = sum(ai * ui for ai, ui in zip(a, u_nom, strict=True)) + b
    neg = max(Fraction(0), -g)
    return neg * neg / norm_sq
