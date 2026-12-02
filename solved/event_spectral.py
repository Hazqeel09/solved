"""Exact Nyquist aliasing, Poisson event-stream frequency CRLB, and Wald stopping bounds."""

from __future__ import annotations

import math
from fractions import Fraction


def nyquist_folded_alias(f_true: Fraction, f_sample: Fraction) -> Fraction:
    """Exact Nyquist folded alias f_s - f_true for f_s/2 < f_true < f_s."""
    if f_sample <= 0 or not (f_sample / 2 < f_true < f_sample):
        raise ValueError("must satisfy f_sample > 0 and f_sample / 2 < f_true < f_sample")
    return f_sample - f_true


def jitter_phasor_attenuation(f0: float, sigma_t: float) -> float:
    """Exact Gaussian timestamp-jitter phasor attenuation exp(-2 pi^2 f0^2 sigma_t^2)."""
    if f0 <= 0.0 or sigma_t < 0.0:
        raise ValueError("f0 must be positive and sigma_t non-negative")
    return math.exp(-2.0 * (math.pi**2) * (f0**2) * (sigma_t**2))


def max_jitter_for_attenuation(f0: float, delta: float) -> float:
    """Exact jitter ceiling sqrt(-ln(1 - delta)) / (sqrt(2) * pi * f0)."""
    if f0 <= 0.0 or not (0.0 < delta < 1.0):
        raise ValueError("f0 must be positive and delta strictly in (0, 1)")
    return math.sqrt(-math.log(1.0 - delta)) / (math.sqrt(2.0) * math.pi * f0)


def event_frequency_crlb(
    window_t: float, lambda_sig: float, lambda_bg: float, f0: float, sigma_t: float
) -> float:
    """Exact inhomogeneous Poisson event-stream frequency CRLB."""
    if window_t <= 0.0 or lambda_sig <= 0.0 or lambda_bg < 0.0 or f0 <= 0.0 or sigma_t < 0.0:
        raise ValueError("window_t, lambda_sig, f0 must be positive; lambda_bg, sigma_t >= 0")
    return (
        6.0
        * (lambda_sig + 2.0 * lambda_bg)
        * math.exp(4.0 * (math.pi**2) * (f0**2) * (sigma_t**2))
        / ((math.pi**2) * (window_t**3) * (lambda_sig**2))
    )


def poisson_kl_rate(lambda1: float, lambda0: float) -> float:
    """Exact per-unit-time Poisson KL divergence rate lambda1 ln(lambda1/lambda0) - lambda1 + lambda0."""
    if lambda1 <= 0.0 or lambda0 <= 0.0:
        raise ValueError("rates must be strictly positive")
    return lambda1 * math.log(lambda1 / lambda0) - lambda1 + lambda0


def wald_stopping_lower_bounds(alpha: float, beta: float, d_kl: float) -> tuple[float, float]:
    """Return (asymptotic_floor, exact_binary_KL_floor) on E[T_stop]."""
    if not (0.0 < alpha < 1.0) or not (0.0 < beta < 1.0) or alpha + beta >= 1.0 or d_kl <= 0.0:
        raise ValueError("must satisfy alpha, beta in (0,1), alpha + beta < 1, and d_kl > 0")
    d_bin = (1.0 - beta) * math.log((1.0 - beta) / alpha) + beta * math.log(beta / (1.0 - alpha))
    asymp = ((1.0 - beta) * math.log(1.0 / alpha) - math.log(2.0)) / d_kl
    return asymp, d_bin / d_kl
