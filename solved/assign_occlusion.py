"""Exact rational and floating-point oracles for assignment swaps and occlusion horizons."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def hungarian_two_track_costs(
    x1: Sequence[Fraction],
    x2: Sequence[Fraction],
    z1: Sequence[Fraction],
    z2: Sequence[Fraction],
) -> tuple[Fraction, Fraction]:
    """Return (true-assignment squared cost, swapped-assignment squared cost)."""
    if not (len(x1) == len(x2) == len(z1) == len(z2) and len(x1) > 0):
        raise ValueError("all vectors must be non-empty and have matching dimension")
    c_true = sum(((a - b) ** 2 for a, b in zip(z1, x1, strict=True)), Fraction(0)) + sum(
        ((a - b) ** 2 for a, b in zip(z2, x2, strict=True)), Fraction(0)
    )
    c_swap = sum(((a - b) ** 2 for a, b in zip(z1, x2, strict=True)), Fraction(0)) + sum(
        ((a - b) ** 2 for a, b in zip(z2, x1, strict=True)), Fraction(0)
    )
    return c_true, c_swap


def gaussian_swap_chernoff_margin(delta_prob: float) -> float:
    """Minimum Mahalanobis separation sqrt(8 ln(1 / (2 delta))) certifying swap rate <= delta."""
    if not (0.0 < delta_prob <= 0.5):
        raise ValueError("delta_prob must lie in (0, 0.5]")
    return math.sqrt(8.0 * math.log(1.0 / (2.0 * delta_prob)))


def joint_spectral_mahalanobis(
    spatial_sep: float, sigma_pos: float, feature_sep: float, sigma_feat: float
) -> float:
    """Joint Mahalanobis distance sqrt((Delta / sigma)^2 + (Delta_f / sigma_f)^2)."""
    if sigma_pos <= 0.0 or sigma_feat <= 0.0 or spatial_sep < 0.0 or feature_sep < 0.0:
        raise ValueError("sigmas must be positive and separations nonnegative")
    return math.hypot(spatial_sep / sigma_pos, feature_sep / sigma_feat)


def max_safe_occlusion_steps(
    p0: Fraction, q_step: Fraction, r_cap: Fraction, kappa: Fraction
) -> tuple[Fraction, int]:
    """Return (exact real ceiling ((R_cap/kappa)^2 - P0)/Q, integer floor k_max)."""
    if p0 < 0 or q_step <= 0 or r_cap <= 0 or kappa <= 0:
        raise ValueError("require p0 >= 0, q_step > 0, r_cap > 0, kappa > 0")
    real_limit = ((r_cap / kappa) ** 2 - p0) / q_step
    k_max = math.floor(real_limit) if real_limit >= 0 else -1
    return real_limit, k_max


def should_continue_blind_occlusion(k_go: int, k_max: int) -> bool:
    """Certified feasibility decision rule: continue iff k_go <= k_max."""
    if k_go < 0:
        raise ValueError("k_go must be nonnegative")
    return k_go <= k_max
