"""Exact rational and numerical oracles for Markov mixing, L2-TV bridge, and Cheeger bounds."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def tv_and_chi_square(pi: Sequence[Fraction], mu: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    """Return (2*TV(mu, pi) = sum |mu_i - pi_i|, chi2 = sum pi_i (mu_i/pi_i - 1)^2)."""
    if not pi or len(pi) != len(mu):
        raise ValueError("nonempty equal-length distributions required")
    if any(p <= 0 for p in pi) or sum(pi, Fraction(0, 1)) != 1:
        raise ValueError("pi must be strictly positive and sum to 1")
    two_tv = sum((abs(m - p) for m, p in zip(mu, pi)), Fraction(0, 1))
    chi2 = sum((p * (m / p - 1) ** 2 for m, p in zip(mu, pi)), Fraction(0, 1))
    return two_tv, chi2


def spectral_mixing_time_ceiling(gap_gamma: float, pi_min: float, eps: float) -> float:
    """Return exact L2 mixing-time ceiling ln(1 / (2 * eps * sqrt(pi_min))) / gamma."""
    if gap_gamma <= 0.0 or not (0.0 < pi_min <= 1.0) or eps <= 0.0:
        raise ValueError("require gap_gamma > 0, pi_min in (0, 1], eps > 0")
    return math.log(1.0 / (2.0 * eps * math.sqrt(pi_min))) / gap_gamma


def cheeger_relaxation_sandwich(conductance_phi: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact Cheeger relaxation-time sandwich (1 / (2 phi), 2 / phi^2)."""
    if conductance_phi <= 0 or conductance_phi > 1:
        raise ValueError("conductance_phi must lie in (0, 1]")
    return Fraction(1, 1) / (Fraction(2, 1) * conductance_phi), Fraction(2, 1) / (
        conductance_phi * conductance_phi
    )
