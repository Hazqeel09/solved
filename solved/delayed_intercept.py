"""Blind-window pursuit values (exact rationals) and elementary delayed-intercept lemmas."""

from __future__ import annotations

import math
from fractions import Fraction


def latency_squared_miss_floor(a_evader: Fraction, delay: Fraction) -> Fraction:
    """Two-point floor (1/2) a_e tau^2 (half the distance between the two extreme jinks)."""
    if a_evader < 0 or delay < 0:
        raise ValueError("a_evader and delay must be non-negative")
    return (a_evader * delay * delay) / 2


def actuator_lag_deficit(a_pursuer: float, tau_a: float, t: float) -> float:
    """First-order actuator-lag displacement deficit a_p * tau_a * (t - tau_a (1 - exp(-t/tau_a)))."""
    if a_pursuer <= 0.0 or tau_a <= 0.0 or t <= 0.0:
        raise ValueError("a_pursuer, tau_a, and t must be strictly positive")
    return a_pursuer * tau_a * (t - tau_a * (1.0 - math.exp(-t / tau_a)))


def max_feasible_delay(r_cap: float, noise_margin: float, a_evader: float) -> float:
    """The value sqrt(2 (R - m) / a_e): tau <= this iff a_e tau^2 / 2 + m <= R."""
    if a_evader <= 0.0 or noise_margin < 0.0 or noise_margin >= r_cap:
        raise ValueError("must satisfy a_evader > 0 and 0 <= noise_margin < r_cap")
    return math.sqrt(2.0 * (r_cap - noise_margin) / a_evader)


def pursuit_closure_time(d0: float, a_pursuer: float, a_evader: float) -> float:
    """Time sqrt(2 d0 / (a_p - a_e)) to close the gap d0 under constant accelerations from rest."""
    if d0 <= 0.0 or a_pursuer <= a_evader:
        raise ValueError("must satisfy d0 > 0 and a_pursuer > a_evader")
    return math.sqrt(2.0 * d0 / (a_pursuer - a_evader))


def ballistic_coast_range_threshold(
    v_close: float, wake_deflection: float, a_evader: float
) -> float:
    """The value V_c * sqrt(2 * w / a_e): d0 < this iff a_e (d0 / V_c)^2 / 2 < w."""
    if v_close <= 0.0 or wake_deflection <= 0.0 or a_evader <= 0.0:
        raise ValueError("v_close, wake_deflection, and a_evader must be strictly positive")
    return v_close * math.sqrt(2.0 * wake_deflection / a_evader)


# ---------------------------------------------------------------------------
# Blind-window pursuit value (PROOF.md Results 1-4); exact rational arithmetic.
# Vectors are tuples of Fractions in R^n. Norms must be rational (exact_norm).
# ---------------------------------------------------------------------------

Vec = tuple[Fraction, ...]


def _frac_sqrt(q: Fraction) -> Fraction:
    """Exact square root of a non-negative Fraction; ValueError if irrational."""
    if q < 0:
        raise ValueError("negative radicand")
    n, d = q.numerator, q.denominator
    rn, rd = math.isqrt(n), math.isqrt(d)
    if rn * rn != n or rd * rd != d:
        raise ValueError("norm is not rational; choose Pythagorean data")
    return Fraction(rn, rd)


def exact_norm(v: Vec) -> Fraction:
    """Euclidean norm of a rational vector, when it is rational."""
    return _frac_sqrt(sum((x * x for x in v), Fraction(0)))


def _sub(u: Vec, v: Vec) -> Vec:
    if len(u) != len(v):
        raise ValueError("dimension mismatch")
    return tuple(a - b for a, b in zip(u, v))


def reach_radius(a_max: Fraction, tau: Fraction) -> Fraction:
    """Radius a_max * tau^2 / 2 of the reachable ball of x'' = a, |a| <= a_max, over time tau."""
    if a_max < 0 or tau < 0:
        raise ValueError("a_max and tau must be non-negative")
    return a_max * tau * tau / 2


def free_flight(x0: Vec, v0: Vec, tau: Fraction) -> Vec:
    """Centre x0 + tau v0 of the reachable ball."""
    if tau < 0 or len(x0) != len(v0):
        raise ValueError("need tau >= 0 and equal dimensions")
    return tuple(x + tau * v for x, v in zip(x0, v0))


def blind_pursuit_value(
    centre_p: Vec, centre_e: Vec, a_pursuer: Fraction, a_evader: Fraction, tau: Fraction
) -> Fraction:
    """Pursuer-first value V = max(0, D - r_P) + r_E with D = |c_P - c_E|."""
    r_p, r_e = reach_radius(a_pursuer, tau), reach_radius(a_evader, tau)
    return max(Fraction(0), exact_norm(_sub(centre_p, centre_e)) - r_p) + r_e


def evader_first_value(
    centre_p: Vec, centre_e: Vec, a_pursuer: Fraction, a_evader: Fraction, tau: Fraction
) -> Fraction:
    """Evader-first value W = max(0, D + r_E - r_P)."""
    r_p, r_e = reach_radius(a_pursuer, tau), reach_radius(a_evader, tau)
    return max(Fraction(0), exact_norm(_sub(centre_p, centre_e)) + r_e - r_p)


def blind_capture_guaranteed(
    centre_p: Vec,
    centre_e: Vec,
    a_pursuer: Fraction,
    a_evader: Fraction,
    tau: Fraction,
    capture_radius: Fraction,
) -> bool:
    """Capture within capture_radius is guaranteed iff r_E <= R and D <= r_P + (R - r_E)."""
    r_p, r_e = reach_radius(a_pursuer, tau), reach_radius(a_evader, tau)
    d = exact_norm(_sub(centre_p, centre_e))
    return r_e <= capture_radius and d <= r_p + (capture_radius - r_e)
