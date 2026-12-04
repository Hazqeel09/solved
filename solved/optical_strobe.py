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
