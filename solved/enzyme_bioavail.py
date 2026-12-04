"""Exact rational oracles for Cheng-Prusoff enzyme inhibition and oral bioavailability barriers."""

from __future__ import annotations

from fractions import Fraction


def competitive_ic50(ki: Fraction, substrate: Fraction, km: Fraction) -> Fraction:
    """Exact competitive Cheng-Prusoff IC50 = K_i * (1 + [S] / K_m)."""
    if ki <= 0 or substrate <= 0 or km <= 0:
        raise ValueError("ki, substrate, and km must be positive")
    return ki * (1 + substrate / km)


def uncompetitive_ic50(ki_prime: Fraction, substrate: Fraction, km: Fraction) -> Fraction:
    """Exact uncompetitive IC50 = K_i' * (1 + K_m / [S])."""
    if ki_prime <= 0 or substrate <= 0 or km <= 0:
        raise ValueError("ki_prime, substrate, and km must be positive")
    return ki_prime * (1 + km / substrate)


def oral_bioavailability(fa: Fraction, fg: Fraction, eh: Fraction) -> Fraction:
    """Exact multiplicative oral bioavailability F = F_a * F_g * (1 - E_H)."""
    if not (0 <= fa <= 1 and 0 <= fg <= 1 and 0 <= eh <= 1):
        raise ValueError("fa, fg, eh must lie in [0, 1]")
    return fa * fg * (1 - eh)


def well_stirred_hepatic_extraction(
    qh: Fraction, fu: Fraction, cl_int: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (hepatic extraction ratio E_H, hepatic availability 1 - E_H)."""
    if qh <= 0 or fu <= 0 or cl_int <= 0:
        raise ValueError("qh, fu, and cl_int must be positive")
    eh = (fu * cl_int) / (qh + fu * cl_int)
    return eh, 1 - eh
