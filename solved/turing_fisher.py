"""Exact rational and numerical oracles for Turing instability and Fisher-KPP wave speeds."""

from __future__ import annotations

import math
from fractions import Fraction


def turing_det_poly(
    du: Fraction, dv: Fraction, a: Fraction, b: Fraction, c: Fraction, d: Fraction, q: Fraction
) -> Fraction:
    """Evaluate diffused Jacobian determinant Du*Dv*q^2 - (Dv*a + Du*d)*q + (a*d - b*c)."""
    if du < 0 or dv < 0 or q < 0:
        raise ValueError("du, dv, and q must be nonnegative")
    return du * dv * q * q - (dv * a + du * d) * q + (a * d - b * c)


def turing_critical_wavenumber_sq(du: Fraction, dv: Fraction, a: Fraction, d: Fraction) -> Fraction:
    """Return exact critical squared wavenumber q_c = (Dv*a + Du*d) / (2 * Du * Dv)."""
    if du <= 0 or dv <= 0:
        raise ValueError("du and dv must be positive")
    return (dv * a + du * d) / (Fraction(2, 1) * du * dv)


def turing_onset_margin(du: float, dv: float, a: float, b: float, c: float, d: float) -> float:
    """Return Turing bifurcation margin (Dv*a + Du*d) - 2*sqrt(Du*Dv*(a*d - b*c))."""
    det_j = a * d - b * c
    if du <= 0.0 or dv <= 0.0 or det_j <= 0.0:
        raise ValueError("du > 0, dv > 0, and det(J) > 0 required")
    return (dv * a + du * d) - 2.0 * math.sqrt(du * dv * det_j)


def fisher_kpp_min_speed(diff_d: float, growth_r: float) -> tuple[float, float]:
    """Return (c_star, lambda_star) = (2*sqrt(D*r), -sqrt(r/D)) for Fisher-KPP waves."""
    if diff_d <= 0.0 or growth_r <= 0.0:
        raise ValueError("diff_d and growth_r must be positive")
    return 2.0 * math.sqrt(diff_d * growth_r), -math.sqrt(growth_r / diff_d)
