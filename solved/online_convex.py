"""Exact rational and numerical oracles for OGD regret and AdaGrad telescoping."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def ogd_optimal_bound(diameter_d: float, grad_g: float, horizon_t: int) -> tuple[float, float]:
    """Return (eta_star = D / (G sqrt(T)), regret_bound = D G sqrt(T))."""
    if diameter_d <= 0.0 or grad_g <= 0.0 or horizon_t < 1:
        raise ValueError("require positive D, G and horizon_t >= 1")
    st = math.sqrt(float(horizon_t))
    return diameter_d / (grad_g * st), diameter_d * grad_g * st


def adagrad_telescoping_sum(sq_grads: Sequence[float], init_s0: float = 0.0) -> tuple[float, float]:
    """Return (sum a_k / sqrt(S_{k+1}), 2 * (sqrt(S_T) - sqrt(S_0)))."""
    if not sq_grads or init_s0 < 0.0 or any(a < 0.0 for a in sq_grads):
        raise ValueError("nonempty nonnegative sq_grads and init_s0 >= 0 required")
    s = init_s0
    total = 0.0
    for a in sq_grads:
        s += a
        if s <= 0.0:
            raise ValueError("partial sums S_{k+1} must be positive")
        total += a / math.sqrt(s)
    return total, 2.0 * (math.sqrt(s) - math.sqrt(init_s0))


def strong_convex_step_residual(mu: Fraction, step_t: int) -> Fraction:
    """Verify exact Hazan-Agarwal-Kale 1/eta_t - 1/eta_{t-1} - mu = 0 for t >= 1."""
    if mu <= 0 or step_t < 1:
        raise ValueError("mu > 0 and step_t >= 1 required")
    inv_t = mu * Fraction(step_t, 1)
    inv_prev = mu * Fraction(step_t - 1, 1)
    return inv_t - inv_prev - mu
