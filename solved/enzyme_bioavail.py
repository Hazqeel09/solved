"""Exact rational tools for Cheng-Prusoff IC50 relations and ADME factor arithmetic.

Modelling assumptions: standard steady-state Michaelis-Menten rate laws with a competitive or an
uncompetitive inhibitor; a well-stirred liver with elimination rate ``fu * CLint * Cout``.
IC50 here means the inhibitor concentration at which the rate is half of the uninhibited rate at
the same substrate concentration.
"""

from __future__ import annotations

from fractions import Fraction


def _positive(**values: Fraction) -> None:
    for name, value in values.items():
        if value <= 0:
            raise ValueError(f"{name} must be positive")


def competitive_rate(
    vmax: Fraction, km: Fraction, ki: Fraction, substrate: Fraction, inhibitor: Fraction
) -> Fraction:
    """Michaelis-Menten rate with a competitive inhibitor: Vmax S / (Km (1 + I/Ki) + S)."""
    _positive(vmax=vmax, km=km, ki=ki, substrate=substrate)
    if inhibitor < 0:
        raise ValueError("inhibitor must be nonnegative")
    return vmax * substrate / (km * (1 + inhibitor / ki) + substrate)


def uncompetitive_rate(
    vmax: Fraction, km: Fraction, ki_prime: Fraction, substrate: Fraction, inhibitor: Fraction
) -> Fraction:
    """Michaelis-Menten rate with an uncompetitive inhibitor: Vmax S / (Km + S (1 + I/Ki'))."""
    _positive(vmax=vmax, km=km, ki_prime=ki_prime, substrate=substrate)
    if inhibitor < 0:
        raise ValueError("inhibitor must be nonnegative")
    return vmax * substrate / (km + substrate * (1 + inhibitor / ki_prime))


def competitive_ic50(ki: Fraction, substrate: Fraction, km: Fraction) -> Fraction:
    """Cheng-Prusoff competitive IC50 = K_i * (1 + [S] / K_m)."""
    _positive(ki=ki, substrate=substrate, km=km)
    return ki * (1 + substrate / km)


def uncompetitive_ic50(ki_prime: Fraction, substrate: Fraction, km: Fraction) -> Fraction:
    """Cheng-Prusoff uncompetitive IC50 = K_i' * (1 + K_m / [S])."""
    _positive(ki_prime=ki_prime, substrate=substrate, km=km)
    return ki_prime * (1 + km / substrate)


def oral_bioavailability(fa: Fraction, fg: Fraction, eh: Fraction) -> Fraction:
    """Product F = F_a * F_g * (1 - E_H) of three numbers in [0, 1] (arithmetic only)."""
    if not (0 <= fa <= 1 and 0 <= fg <= 1 and 0 <= eh <= 1):
        raise ValueError("fa, fg, eh must lie in [0, 1]")
    return fa * fg * (1 - eh)


def well_stirred_hepatic_extraction(
    qh: Fraction, fu: Fraction, cl_int: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (E_H, 1 - E_H) with E_H = fu CLint / (Q_H + fu CLint) (well-stirred liver)."""
    _positive(qh=qh, fu=fu, cl_int=cl_int)
    eh = (fu * cl_int) / (qh + fu * cl_int)
    return eh, 1 - eh
