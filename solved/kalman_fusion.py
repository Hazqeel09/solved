"""Exact Kalman filtering optimality, steady-state DARE, information fusion, and delay inflation."""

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
    """Return exact steady-state (prior P*, posterior P+ = P* - Q) for scalar random walk."""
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
