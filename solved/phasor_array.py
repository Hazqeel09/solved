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


def combiner_moments_by_enumeration(
    num_elements: int, amp: Fraction, noise_amp: Fraction
) -> tuple[Fraction, Fraction]:
    """Exact mean and variance of Y = sum_m (amp + n_m) with independent n_m = +-noise_amp.

    Enumerates all 2^M equiprobable noise sign patterns (independent oracle for the
    coherent-combining SNR gain: the noise variance of each element is noise_amp^2).
    """
    if num_elements <= 0 or num_elements > 16:
        raise ValueError("num_elements must lie in 1..16 for exact enumeration")
    total = Fraction(0)
    total_sq = Fraction(0)
    count = 1 << num_elements
    for pattern in range(count):
        y = Fraction(0)
        for m in range(num_elements):
            sign = 1 if (pattern >> m) & 1 else -1
            y += amp + sign * noise_amp
        total += y
        total_sq += y * y
    mean = total / count
    return mean, total_sq / count - mean * mean


def alias_pairs_on_grid(
    spacing_d: Fraction, wavelength: Fraction, grid_steps: int
) -> list[tuple[Fraction, Fraction]]:
    """Brute-force pairs s1 != s2 on the grid {k/grid_steps} in (-1, 1) with phase gap 2*pi*n, n != 0.

    The phase difference is 2*pi*(d/lambda)*(s1 - s2), so a pair aliases when
    (d/lambda)*(s1 - s2) is a nonzero integer.
    """
    if spacing_d <= 0 or wavelength <= 0 or grid_steps <= 0:
        raise ValueError("spacing, wavelength and grid_steps must be positive")
    points = [Fraction(k, grid_steps) for k in range(-grid_steps + 1, grid_steps)]
    ratio = spacing_d / wavelength
    pairs = []
    for s1 in points:
        for s2 in points:
            if s1 > s2:
                turns = ratio * (s1 - s2)
                if turns.denominator == 1 and turns != 0:
                    pairs.append((s1, s2))
    return pairs


def first_null_scan(num_elements: int, steps: int = 400) -> float:
    """Smallest grid psi in (0, pi] where |array factor|^2 < 1e-9 (float sanity scan, not a certificate)."""
    if num_elements < 2 or steps <= 0:
        raise ValueError("need num_elements >= 2 and steps > 0")
    for k in range(1, steps + 1):
        psi = math.pi * k / steps
        if ula_array_factor_sq(num_elements, psi) < 1e-9:
            return psi
    raise ValueError("no null found on grid")
