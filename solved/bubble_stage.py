"""Exact Minnaert acoustic bubble resonance, selective rupture, and Leslie stage leverage."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def minnaert_constant(gamma: float, pressure_p0: float, density: float) -> float:
    """Minnaert frequency-radius product C_M = sqrt(3 * gamma * P0 / rho) / (2 * pi)."""
    if gamma <= 0.0 or pressure_p0 <= 0.0 or density <= 0.0:
        raise ValueError("gamma, pressure_p0, and density must be strictly positive")
    return math.sqrt(3.0 * gamma * pressure_p0 / density) / (2.0 * math.pi)


def minnaert_sweep_band(
    gamma: float, pressure_p0: float, density: float, r_min: float, r_max: float
) -> tuple[float, float]:
    """Exact swept frequency band [f_min, f_max] covering cavity radii [r_min, r_max]."""
    if r_min <= 0.0 or r_max < r_min:
        raise ValueError("must satisfy 0 < r_min <= r_max")
    cm = minnaert_constant(gamma, pressure_p0, density)
    return cm / r_max, cm / r_min


def cavity_magnification(freq_ratio: float, damping_zeta: float) -> float:
    """Linearized Rayleigh-Plesset harmonic magnification 1 / sqrt((1 - r^2)^2 + (2 zeta r)^2)."""
    if freq_ratio <= 0.0 or damping_zeta <= 0.0:
        raise ValueError("freq_ratio and damping_zeta must be strictly positive")
    return 1.0 / math.sqrt((1.0 - freq_ratio**2) ** 2 + (2.0 * damping_zeta * freq_ratio) ** 2)


def leslie_r0(
    juvenile_survivals: Sequence[Fraction], adult_survival: Fraction, fecundity: Fraction
) -> Fraction:
    """Exact stage-structured net reproduction number R0 = F * (prod s_j) / (1 - s_A)."""
    if not juvenile_survivals or any(s <= 0 or s > 1 for s in juvenile_survivals):
        raise ValueError("juvenile_survivals must be non-empty in (0, 1]")
    if adult_survival < 0 or adult_survival >= 1 or fecundity <= 0:
        raise ValueError("must satisfy 0 <= adult_survival < 1 and fecundity > 0")
    prod = Fraction(1)
    for s in juvenile_survivals:
        prod *= s
    return (fecundity * prod) / (1 - adult_survival)


def survival_elasticity_ratio(adult_survival: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (E_J, E_A, E_J / E_A) with phase transition at s_A = 1/2."""
    if adult_survival <= 0 or adult_survival >= 1:
        raise ValueError("adult_survival must lie strictly in (0, 1)")
    ej = Fraction(1)
    ea = adult_survival / (1 - adult_survival)
    return ej, ea, ej / ea


def euler_lotka_value(net_fertilities: Sequence[Fraction], growth_rate: Fraction) -> Fraction:
    """Exact Euler-Lotka sum Phi(lambda) = sum_{a=1}^n c_a / lambda^a."""
    if not net_fertilities or any(c < 0 for c in net_fertilities) or growth_rate <= 0:
        raise ValueError("net_fertilities must be non-empty nonnegative and growth_rate > 0")
    return sum(c / (growth_rate ** (idx + 1)) for idx, c in enumerate(net_fertilities))
