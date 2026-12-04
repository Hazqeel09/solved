"""Exact rational and numerical oracles for Renyi differential privacy composition."""

from __future__ import annotations

import math
from fractions import Fraction


def gaussian_rdp(alpha: Fraction, sensitivity: Fraction, sigma: Fraction) -> Fraction:
    """Return exact Gaussian mechanism Renyi divergence alpha * Delta^2 / (2 sigma^2)."""
    if alpha <= 1 or sensitivity <= 0 or sigma <= 0:
        raise ValueError("require alpha > 1, sensitivity > 0, sigma > 0")
    return alpha * sensitivity * sensitivity / (Fraction(2, 1) * sigma * sigma)


def optimal_rdp_to_dp(quad_coeff_b: float, delta: float) -> tuple[float, float]:
    """Return (alpha_star, eps_star) minimizing alpha*B + ln(1/delta)/(alpha - 1) over alpha > 1."""
    if quad_coeff_b <= 0.0 or not (0.0 < delta < 1.0):
        raise ValueError("require quad_coeff_b > 0 and delta in (0, 1)")
    log_inv_d = math.log(1.0 / delta)
    a_star = 1.0 + math.sqrt(log_inv_d / quad_coeff_b)
    eps_star = quad_coeff_b + 2.0 * math.sqrt(quad_coeff_b * log_inv_d)
    return a_star, eps_star


def min_noise_variance_for_rdp(
    steps_t: Fraction, alpha: Fraction, sensitivity: Fraction, target_eps: Fraction
) -> Fraction:
    """Return exact privacy-utility variance floor T * alpha * Delta^2 / (2 * eps)."""
    if steps_t <= 0 or alpha <= 1 or sensitivity <= 0 or target_eps <= 0:
        raise ValueError("invalid RDP parameters")
    return steps_t * alpha * sensitivity * sensitivity / (Fraction(2, 1) * target_eps)
