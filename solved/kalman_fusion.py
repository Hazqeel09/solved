"""Kalman filtering optimality, steady-state DARE, information fusion, and delay inflation."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def kalman_posterior_variance(prior_p: Fraction, meas_r: Fraction, gain_k: Fraction) -> Fraction:
    """Exact linear-update posterior variance (1 - K)^2 * P + K^2 * R."""
    if prior_p <= 0 or meas_r <= 0:
        raise ValueError("prior_p and meas_r must be strictly positive")
    return (1 - gain_k) ** 2 * prior_p + gain_k * gain_k * meas_r


def optimal_kalman_gain_and_var(prior_p: Fraction, meas_r: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact (K* = P / (P + R), P+ = P * R / (P + R))."""
    if prior_p <= 0 or meas_r <= 0:
        raise ValueError("prior_p and meas_r must be strictly positive")
    return prior_p / (prior_p + meas_r), (prior_p * meas_r) / (prior_p + meas_r)


def scalar_dare_steady_state(process_q: float, meas_r: float) -> tuple[float, float]:
    """Return float (non-certificate) steady-state (prior P*, posterior P+ = P* - Q) for scalar random walk."""
    if process_q <= 0.0 or meas_r <= 0.0:
        raise ValueError("process_q and meas_r must be strictly positive")
    p_star = 0.5 * (process_q + math.sqrt(process_q * process_q + 4.0 * process_q * meas_r))
    return p_star, p_star - process_q


def information_form_fusion(prior_p0: Fraction, sensor_vars: Sequence[Fraction]) -> Fraction:
    """Exact fused variance 1 / (1 / P0 + sum_k 1 / R_k)."""
    if prior_p0 <= 0 or any(r <= 0 for r in sensor_vars):
        raise ValueError("prior_p0 and all sensor variances must be strictly positive")
    precision = Fraction(1, 1) / prior_p0 + sum(Fraction(1, 1) / r for r in sensor_vars)
    return Fraction(1, 1) / precision


def nis_update_identity(
    prior_p: Fraction, meas_r: Fraction, innovation: Fraction
) -> tuple[Fraction, Fraction]:
    """Return exact (state_update_sq, nis = nu^2 / (P + R))."""
    if prior_p <= 0 or meas_r <= 0:
        raise ValueError("prior_p and meas_r must be strictly positive")
    s = prior_p + meas_r
    dx = (prior_p / s) * innovation
    nis = (innovation * innovation) / s
    return dx * dx, nis


def riccati_step(prior_p: Fraction, process_q: Fraction, meas_r: Fraction) -> Fraction:
    """One exact scalar Riccati step P -> P R / (P + R) + Q (random-walk state, direct measurement)."""
    if prior_p < 0 or process_q <= 0 or meas_r <= 0:
        raise ValueError("require prior_p >= 0, process_q > 0, meas_r > 0")
    return prior_p * meas_r / (prior_p + meas_r) + process_q


def riccati_iterate(
    prior_p: Fraction, process_q: Fraction, meas_r: Fraction, steps: int
) -> Fraction:
    """Exact `steps`-fold Riccati iteration starting from prior_p >= 0."""
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    p = prior_p
    for _ in range(steps):
        p = riccati_step(p, process_q, meas_r)
    return p


def scalar_dare_bounds(
    process_q: Fraction, meas_r: Fraction, digits: int = 30
) -> tuple[Fraction, Fraction]:
    """Rational bracket [lo, hi] with lo <= P* <= hi, P* = (Q + sqrt(Q^2 + 4 Q R)) / 2, using
    exact integer square roots; hi - lo <= 10^-digits."""
    if process_q <= 0 or meas_r <= 0 or digits < 0:
        raise ValueError("require process_q > 0, meas_r > 0, digits >= 0")
    scale = 10**digits
    rad = process_q * process_q + 4 * process_q * meas_r
    # floor(sqrt(rad) * scale) via integer arithmetic on rad * scale^2
    num = rad.numerator * scale * scale // rad.denominator
    root = math.isqrt(num)
    lo_s, hi_s = Fraction(root, scale), Fraction(root + 1, scale)
    return (process_q + lo_s) / 2, (process_q + hi_s) / 2


def sequential_fusion(prior_p0: Fraction, sensor_vars: Sequence[Fraction]) -> Fraction:
    """Fuse sensors one at a time with the optimal gain: P -> P R / (P + R) per sensor."""
    if prior_p0 <= 0 or any(r <= 0 for r in sensor_vars):
        raise ValueError("prior_p0 and all sensor variances must be strictly positive")
    p = prior_p0
    for r in sensor_vars:
        p = p * r / (p + r)
    return p


def nis(prior_p: Fraction, meas_r: Fraction, innovation: Fraction) -> Fraction:
    """Normalized innovation squared nu^2 / (P + R)."""
    return nis_update_identity(prior_p, meas_r, innovation)[1]
