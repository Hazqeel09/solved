"""Exact coherent phasor array gain, ULA Dirichlet pattern, spatial Nyquist, and matched filter."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def coherent_array_snr(num_elements: int, amp: Fraction, noise_var: Fraction) -> Fraction:
    """Exact coherent array SNR (M * A)^2 / (M * sigma^2) = M * A^2 / sigma^2."""
    if num_elements <= 0 or noise_var <= 0:
        raise ValueError("num_elements and noise_var must be strictly positive")
    return Fraction(num_elements) * (amp * amp) / noise_var


def ula_array_factor_sq(num_elements: int, psi: float) -> float:
    """Exact ULA array factor squared magnitude |sum_{m=0}^{M-1} exp(i m psi)|^2."""
    if num_elements <= 0:
        raise ValueError("num_elements must be positive")
    c_sum = sum(math.cos(m * psi) for m in range(num_elements))
    s_sum = sum(math.sin(m * psi) for m in range(num_elements))
    return c_sum * c_sum + s_sum * s_sum


def grating_lobe_alias_pair(spacing_d: Fraction, wavelength: Fraction) -> tuple[Fraction, Fraction]:
    """Construct exact alias direction cosines (s1, s2) in (-1, 1) whenever d > wavelength / 2."""
    if spacing_d <= 0 or wavelength <= 0:
        raise ValueError("spacing_d and wavelength must be positive")
    if spacing_d <= wavelength / 2:
        raise ValueError("no grating lobe exists when d <= wavelength / 2")
    s1 = wavelength / (2 * spacing_d)
    return s1, -s1


def matched_filter_snr(steering: Sequence[Fraction], weights: Sequence[Fraction]) -> Fraction:
    """Exact beamforming output SNR (sum w_m a_m)^2 / (sum w_m^2)."""
    if not steering or len(steering) != len(weights):
        raise ValueError("steering and weights must be non-empty of equal length")
    w_sq = sum(w * w for w in weights)
    if w_sq <= 0:
        raise ValueError("weights must be nonzero")
    inner = sum(w * a for w, a in zip(weights, steering, strict=True))
    return (inner * inner) / w_sq
