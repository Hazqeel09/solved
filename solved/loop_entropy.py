"""Loop-closure entropy and the constant-ΔCp Gibbs-Helmholtz stability curve.

Modelling assumptions (not derived here): the Gaussian-chain loop entropy
``-(3/2) R ln n`` (Jacobson-Stockmayer ring-closure law, up to an additive constant) and a
temperature-independent heat capacity change ``dcp`` of unfolding.  Stability is the free-energy
difference unfolded minus folded.
"""

from __future__ import annotations

import math
from fractions import Fraction

import mpmath


def jacobson_stockmayer_entropy(gas_r: float, loop_len: float) -> float:
    """Return the loop-closure entropy term -(3/2) R ln(n) (additive constant dropped)."""
    if gas_r <= 0.0 or loop_len < 1.0:
        raise ValueError("gas_r > 0 and loop_len >= 1 required")
    return -1.5 * gas_r * math.log(loop_len)


def cyclization_ddg(gas_r: float, temp: float, loop_len: float) -> float:
    """Return the entropic free-energy term T * (3/2) * R * ln(n) = -T * loop_entropy(n).

    It is a cost of closing a loop; it stabilises a folded state only through the lowered
    entropy of the unfolded state (modelling assumption).
    """
    if gas_r <= 0.0 or temp <= 0.0 or loop_len <= 1.0:
        raise ValueError("gas_r > 0, temp > 0, and loop_len > 1 required")
    return temp * 1.5 * gas_r * math.log(loop_len)


def gibbs_helmholtz_stability(dhm: float, tm: float, dcp: float, temp: float) -> float:
    """Evaluate dG(T) = dHm (1 - T/Tm) - dCp ((Tm - T) + T ln(T/Tm))."""
    if tm <= 0.0 or dcp < 0.0 or temp <= 0.0:
        raise ValueError("tm and temp must be positive and dcp nonnegative")
    return dhm * (1.0 - temp / tm) - dcp * ((tm - temp) + temp * math.log(temp / tm))


def stability_derivative(dhm: float, tm: float, dcp: float, temp: float) -> float:
    """Evaluate dG'(T) = -dHm/Tm - dCp ln(T/Tm)."""
    if tm <= 0.0 or dcp < 0.0 or temp <= 0.0:
        raise ValueError("tm and temp must be positive and dcp nonnegative")
    return -dhm / tm - dcp * math.log(temp / tm)


def max_stability_temperature(dhm: float, tm: float, dcp: float) -> float:
    """Return Ts = Tm exp(-dHm / (Tm dCp)), the unique maximiser of dG (needs dCp > 0)."""
    if tm <= 0.0 or dcp <= 0.0:
        raise ValueError("tm and dcp must be positive")
    return tm * math.exp(-dhm / (tm * dcp))


def cold_denaturation_temperature(dhm: float, tm: float, dcp: float) -> float | None:
    """Return the zero Tc < Ts of dG (cold denaturation), or None if there is none.

    Requires dHm > 0 (so Ts < Tm). By strict monotonicity of dG on (0, Ts] a zero exists iff
    the limit dG(0+) = dHm - dCp Tm is negative.  Found by bisection in 50-digit arithmetic.
    """
    if tm <= 0.0 or dcp <= 0.0 or dhm <= 0.0:
        raise ValueError("tm, dcp, dhm must be positive")
    if dhm - dcp * tm >= 0.0:
        return None
    with mpmath.workdps(50):
        h, t, c = mpmath.mpf(dhm), mpmath.mpf(tm), mpmath.mpf(dcp)

        def g(x):
            return h * (1 - x / t) - c * ((t - x) + x * mpmath.log(x / t))

        hi = t * mpmath.exp(-h / (t * c))
        lo = mpmath.mpf(10) ** -40
        for _ in range(200):
            mid = (lo + hi) / 2
            if g(mid) < 0:
                lo = mid
            else:
                hi = mid
        return float((lo + hi) / 2)


def linear_tm_shift(ddg: Fraction, dsm: Fraction) -> Fraction:
    """Melting-temperature shift dTm = ddG / dSm for dCp neglected and constant ddG > 0."""
    if dsm <= 0 or ddg <= 0:
        raise ValueError("ddg and dsm must be positive")
    return ddg / dsm


def tm_with_entropic_stabilization(dsm: Fraction, tm: Fraction, c: Fraction) -> Fraction:
    """Root of dSm (Tm - T) + c T = 0, i.e. dSm Tm / (dSm - c), for 0 < c < dSm."""
    if tm <= 0 or dsm <= 0 or not 0 < c < dsm:
        raise ValueError("tm > 0, dsm > 0 and 0 < c < dsm required")
    return dsm * tm / (dsm - c)
