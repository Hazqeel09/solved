"""Minnaert bubble resonance constants and Leslie stage-structured R0 helpers."""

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
    """Damped-oscillator magnification factor (float) 1 / sqrt((1 - r^2)^2 + (2 zeta r)^2)."""
    if freq_ratio <= 0.0 or damping_zeta <= 0.0:
        raise ValueError("freq_ratio and damping_zeta must be strictly positive")
    return 1.0 / math.sqrt((1.0 - freq_ratio**2) ** 2 + (2.0 * damping_zeta * freq_ratio) ** 2)


def leslie_r0(
    juvenile_survivals: Sequence[Fraction], adult_survival: Fraction, fecundity: Fraction
) -> Fraction:
    """Exact stage-structured net reproduction number R0 = F * (prod s_j) / (1 - s_A)."""
    if any(s <= 0 or s > 1 for s in juvenile_survivals):
        raise ValueError("juvenile_survivals must lie in (0, 1]")
    if adult_survival < 0 or adult_survival >= 1 or fecundity <= 0:
        raise ValueError("must satisfy 0 <= adult_survival < 1 and fecundity > 0")
    prod = Fraction(1)
    for s in juvenile_survivals:
        prod *= s
    return (fecundity * prod) / (1 - adult_survival)


def survival_elasticity_ratio(adult_survival: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (E_J, E_A, E_J / E_A); E_A = E_J exactly when s_A = 1/2."""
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


def minnaert_frequency_from_stiffness(
    gamma: float, pressure_p0: float, density: float, radius: float
) -> float:
    """Frequency sqrt(k / m) / (2 pi) with k = 12 pi gamma P0 R (from the polytropic law) and
    effective liquid mass m = 4 pi rho R^3 (incompressible radial flow). Equals C_M / R."""
    if min(gamma, pressure_p0, density, radius) <= 0.0:
        raise ValueError("all arguments must be strictly positive")
    stiffness = 12.0 * math.pi * gamma * pressure_p0 * radius
    mass = 4.0 * math.pi * density * radius**3
    return math.sqrt(stiffness / mass) / (2.0 * math.pi)


def magnification_squared(freq_ratio: Fraction, damping_zeta: Fraction) -> Fraction:
    """Exact 1 / H^2 = (1 - r^2)^2 + (2 zeta r)^2 for rational inputs."""
    if freq_ratio <= 0 or damping_zeta <= 0:
        raise ValueError("freq_ratio and damping_zeta must be strictly positive")
    return (1 - freq_ratio**2) ** 2 + (2 * damping_zeta * freq_ratio) ** 2


def r0_elasticities(adult_survival: Fraction) -> tuple[Fraction, Fraction]:
    """Return (E_juvenile, E_adult) = (1, s_A / (1 - s_A)) for R0 = F S_J / (1 - s_A)."""
    ej, ea, _ = survival_elasticity_ratio(adult_survival)
    return ej, ea


def euler_lotka_root_bracket(
    net_fertilities: Sequence[Fraction], iterations: int = 60
) -> tuple[Fraction, Fraction]:
    """Exact-rational bisection bracket [lo, hi] containing the unique positive root of
    Phi(lambda) = 1, where Phi is strictly decreasing. Requires some c_a > 0."""
    if (
        not net_fertilities
        or any(c < 0 for c in net_fertilities)
        or not any(c > 0 for c in net_fertilities)
    ):
        raise ValueError("net_fertilities must be nonnegative with at least one positive entry")
    if iterations < 0:
        raise ValueError("iterations must be nonnegative")
    lo = min(Fraction(1), max(net_fertilities)) / 2
    hi = sum(net_fertilities) + 2
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if euler_lotka_value(net_fertilities, mid) > 1:
            lo = mid
        else:
            hi = mid
    return lo, hi
