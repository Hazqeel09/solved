"""Exact rational and numerical oracles for smooth/PL gradient descent and Nesterov acceleration."""

from __future__ import annotations

import math
from fractions import Fraction


def smooth_descent_factor(lip_l: Fraction, step_eta: Fraction) -> tuple[Fraction, Fraction]:
    """Return (descent_factor = eta - (L/2) eta^2, optimal_factor = 1/(2L))."""
    if lip_l <= 0:
        raise ValueError("lip_l must be positive")
    factor = step_eta - (lip_l / Fraction(2, 1)) * step_eta * step_eta
    return factor, Fraction(1, 1) / (Fraction(2, 1) * lip_l)


def pl_contraction_envelope(mu: float, lip_l: float, steps: int) -> tuple[float, float]:
    """Return (geometric_rate = (1 - mu/L)^k, exp_ceiling = exp(-k * mu/L))."""
    if mu <= 0.0 or lip_l < mu or steps < 0:
        raise ValueError("require 0 < mu <= lip_l and steps >= 0")
    ratio = mu / lip_l
    return (1.0 - ratio) ** steps, math.exp(-float(steps) * ratio)


def nesterov_vs_gd_rates(cond_kappa: float) -> tuple[float, float]:
    """Return (nesterov_rate, gd_rate) for condition number kappa > 1."""
    if cond_kappa <= 1.0:
        raise ValueError("cond_kappa must exceed 1")
    sk = math.sqrt(cond_kappa)
    return (sk - 1.0) / (sk + 1.0), (cond_kappa - 1.0) / (cond_kappa + 1.0)


def condition_iterations_required(cond_kappa: float, target_eps: float) -> float:
    """Return exact iteration floor kappa * ln(1 / eps)."""
    if cond_kappa <= 0.0 or not (0.0 < target_eps < 1.0):
        raise ValueError("require cond_kappa > 0 and target_eps in (0, 1)")
    return cond_kappa * math.log(1.0 / target_eps)
