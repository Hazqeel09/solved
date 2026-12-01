"""Exact antiviral R0 clearance, SIR peak invariant, Michaelis-Menten AUC, and Moran fixation."""

from __future__ import annotations

import math
from fractions import Fraction


def antiviral_critical_efficacy(r0: Fraction) -> Fraction:
    """Exact critical efficacy threshold 1 - 1/R0 required for (1 - eps) R0 < 1."""
    if r0 <= 0:
        raise ValueError("r0 must be strictly positive")
    return 1 - Fraction(1, 1) / r0


def dual_inhibitor_efficacy(eps1: Fraction, eps2: Fraction) -> Fraction:
    """Exact Bliss-independent combined efficacy 1 - (1 - eps1)(1 - eps2)."""
    if not (0 < eps1 < 1) or not (0 < eps2 < 1):
        raise ValueError("efficacies must lie strictly in (0, 1)")
    return 1 - (1 - eps1) * (1 - eps2)


def sir_peak_infected(t0: float, i0: float, r0: float) -> float:
    """Exact Kermack-McKendrick peak infected ceiling T0 + I0 - (T0 / R0)(1 + ln R0)."""
    if t0 <= 0.0 or r0 <= 0.0 or i0 < 0.0:
        raise ValueError("t0, r0 must be positive and i0 non-negative")
    return t0 + i0 - (t0 / r0) * (1.0 + math.log(r0))


def michaelis_menten_auc(vmax: Fraction, km: Fraction, c0: Fraction) -> Fraction:
    """Exact closed-form nonlinear Michaelis-Menten AUC = (C0 / Vmax) * (Km + C0 / 2)."""
    if vmax <= 0 or km <= 0 or c0 <= 0:
        raise ValueError("vmax, km, and c0 must be strictly positive")
    return (c0 / vmax) * (km + c0 / 2)


def mm_superproportional_excess(vmax: Fraction, c0: Fraction, alpha: Fraction) -> Fraction:
    """Exact excess AUC(alpha * C0) - alpha * AUC(C0) = alpha*(alpha - 1)*C0^2 / (2 * Vmax)."""
    if vmax <= 0 or c0 <= 0 or alpha <= 1:
        raise ValueError("vmax, c0 must be positive and alpha > 1")
    return (alpha * (alpha - 1) * c0 * c0) / (2 * vmax)


def moran_fixation_probability(r: Fraction, pop_size: int, initial_mutants: int) -> Fraction:
    """Exact rational Moran birth-death fixation probability rho_i(r, N)."""
    if pop_size <= 0 or initial_mutants < 0 or initial_mutants > pop_size:
        raise ValueError("must satisfy pop_size > 0 and 0 <= initial_mutants <= pop_size")
    if r <= 0:
        raise ValueError("relative fitness r must be strictly positive")
    if r == 1:
        return Fraction(initial_mutants, pop_size)
    inv_r = Fraction(1, 1) / r
    return (1 - inv_r**initial_mutants) / (1 - inv_r**pop_size)
