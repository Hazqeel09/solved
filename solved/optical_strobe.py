"""Exact rational and numerical oracles for optical bloom, strobing, and motion blur."""

from __future__ import annotations

import math
from fractions import Fraction


def gaussian_bloom_radius(i_peak: float, i_thresh: float, sigma: float) -> float:
    """Return exact Gaussian PSF bloom radius sigma * sqrt(2 ln(Ip / Ith))."""
    if i_thresh <= 0.0 or i_peak <= i_thresh or sigma <= 0.0:
        raise ValueError("require 0 < i_thresh < i_peak and sigma > 0")
    return sigma * math.sqrt(2.0 * math.log(i_peak / i_thresh))


def strobe_snr_gain(duty_cycle: float) -> float:
    """Return average-power-limited strobe ambient-noise SNR multiplier 1 / sqrt(d)."""
    if not (0.0 < duty_cycle < 1.0):
        raise ValueError("duty_cycle must lie in (0, 1)")
    return 1.0 / math.sqrt(duty_cycle)


def contrasts(signal: Fraction, background: Fraction) -> tuple[Fraction, Fraction]:
    """Return (weber_contrast, michelson_contrast) for positive signal and background."""
    if signal <= 0 or background <= 0:
        raise ValueError("signal and background must be positive")
    return signal / background, signal / (signal + Fraction(2, 1) * background)


def max_exposure_for_blur(velocity: Fraction, blur_budget: Fraction) -> Fraction:
    """Return exact exposure ceiling pb / v."""
    if velocity <= 0 or blur_budget <= 0:
        raise ValueError("velocity and blur_budget must be positive")
    return blur_budget / velocity


def linear_snr_squared(
    weights: list[Fraction], signal: list[Fraction], variance: list[Fraction]
) -> Fraction:
    """Squared output SNR (sum w s)^2 / (sum w^2 v) of a linear detector over bins."""
    if not (len(weights) == len(signal) == len(variance)) or not weights:
        raise ValueError("weights, signal and variance must be nonempty and equally long")
    if any(v <= 0 for v in variance):
        raise ValueError("variances must be positive")
    den = sum(w * w * v for w, v in zip(weights, variance, strict=True))
    if den == 0:
        raise ValueError("detector has zero noise power (all weights zero)")
    num = sum(w * s for w, s in zip(weights, signal, strict=True)) ** 2
    return num / den


def matched_filter_snr_squared(signal: list[Fraction], variance: list[Fraction]) -> Fraction:
    """Best squared SNR over all linear detectors: sum s^2 / v (Cauchy-Schwarz bound)."""
    if len(signal) != len(variance) or not signal:
        raise ValueError("signal and variance must be nonempty and equally long")
    if any(v <= 0 for v in variance):
        raise ValueError("variances must be positive")
    return sum(s * s / v for s, v in zip(signal, variance, strict=True))


def strobe_best_snr_squared(gate_bins: int, amplitude: Fraction, background: Fraction) -> Fraction:
    """Best squared SNR m a^2 / b of a signal of amplitude a on m gated bins."""
    if gate_bins <= 0 or amplitude <= 0 or background <= 0:
        raise ValueError("gate_bins, amplitude and background must be positive")
    return Fraction(gate_bins) * amplitude**2 / background


def strobe_vs_cw_ratio(n_bins: int, gate_bins: int) -> Fraction:
    """Ratio n / m of best squared SNRs, pulsed (m of n bins) over uniform, at equal energy."""
    if gate_bins <= 0 or gate_bins > n_bins:
        raise ValueError("require 0 < gate_bins <= n_bins")
    return Fraction(n_bins, gate_bins)
