"""Numerical and exact rational oracles for loop-closure entropy and Gibbs-Helmholtz stability."""

from __future__ import annotations

import math
from fractions import Fraction


def jacobson_stockmayer_entropy(gas_r: float, loop_len: float) -> float:
    """Return conformational loop closure entropy -(3/2) R ln(n)."""
    if gas_r <= 0.0 or loop_len < 1.0:
        raise ValueError("gas_r > 0 and loop_len >= 1 required")
    return -1.5 * gas_r * math.log(loop_len)


def cyclization_ddg(gas_r: float, temp: float, loop_len: float) -> float:
    """Return stabilizing cyclization free energy T * (3/2) * R * ln(n)."""
    if gas_r <= 0.0 or temp <= 0.0 or loop_len <= 1.0:
        raise ValueError("gas_r > 0, temp > 0, and loop_len > 1 required")
    return temp * 1.5 * gas_r * math.log(loop_len)


def gibbs_helmholtz_stability(dhm: float, tm: float, dcp: float, temp: float) -> float:
    """Evaluate Gibbs-Helmholtz folding stability DeltaG(T)."""
    if tm <= 0.0 or dcp <= 0.0 or temp <= 0.0:
        raise ValueError("tm, dcp, and temp must be positive")
    return dhm * (1.0 - temp / tm) - dcp * ((tm - temp) + temp * math.log(temp / tm))


def max_stability_temperature(dhm: float, tm: float, dcp: float) -> float:
    """Return exact temperature Ts maximizing Gibbs-Helmholtz stability DeltaG(T)."""
    if tm <= 0.0 or dcp <= 0.0:
        raise ValueError("tm and dcp must be positive")
    return tm * math.exp(-dhm / (tm * dcp))


def linear_tm_shift(ddg: Fraction, dsm: Fraction) -> Fraction:
    """Return exact linear melting temperature shift DeltaTm = DeltaDeltaG / DeltaSm."""
    if dsm <= 0 or ddg <= 0:
        raise ValueError("ddg and dsm must be positive")
    return ddg / dsm
