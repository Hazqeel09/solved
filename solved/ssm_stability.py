"""Exact rational and floating-point oracles for SSM discretization stability, BIBO gain, and horizon."""

from __future__ import annotations

import math
from fractions import Fraction


def discretize_scalar_decay(lam: float, dt: float) -> tuple[float, float, float]:
    """Return (ZOH exp(-lam*dt), Forward Euler 1 - lam*dt, Bilinear Tustin (1-x/2)/(1+x/2))."""
    if lam <= 0.0 or dt <= 0.0:
        raise ValueError("lam and dt must be positive")
    x = lam * dt
    return math.exp(-x), 1.0 - x, (1.0 - 0.5 * x) / (1.0 + 0.5 * x)


def ssm_bibo_gain_bound(
    a: Fraction, b: Fraction, u_max: Fraction, steps: int
) -> tuple[Fraction, Fraction]:
    """Return (finite-horizon BIBO gain |b| U (1 - |a|^T)/(1 - |a|), infinite-horizon |b| U/(1 - |a|))."""
    if abs(a) >= 1 or u_max < 0 or steps < 0:
        raise ValueError("require |a| < 1, u_max >= 0, steps >= 0")
    aa = abs(a)
    inf_gain = abs(b) * u_max / (1 - aa)
    fin_gain = inf_gain * (1 - aa**steps)
    return fin_gain, inf_gain


def ssm_memory_horizon_ceiling(decay: float, eps: float) -> tuple[float, float]:
    """Return (exact ceiling ln(1/eps)/ln(1/a), linearized upper bound ln(1/eps)/(1 - a))."""
    if not (0.0 < decay < 1.0) or not (0.0 < eps < 1.0):
        raise ValueError("decay and eps must lie strictly in (0, 1)")
    exact = math.log(1.0 / eps) / math.log(1.0 / decay)
    linear = math.log(1.0 / eps) / (1.0 - decay)
    return exact, linear
