"""Exact rational and numerical oracles for Le Cam, Pinsker, Fano, and Assouad lower bounds."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def lecam_tv_lower_bound(
    p: Sequence[Fraction], q: Sequence[Fraction], delta: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (tv_distance, lecam_minimax_floor = (delta/2)*(1 - TV)) on a finite space."""
    if not p or len(p) != len(q) or delta <= 0:
        raise ValueError("nonempty equal-length distributions and delta > 0 required")
    if sum(p, Fraction(0, 1)) != 1 or sum(q, Fraction(0, 1)) != 1:
        raise ValueError("p and q must sum to 1")
    if any(x < 0 for x in p) or any(y < 0 for y in q):
        raise ValueError("probabilities must be nonnegative")
    tv = sum((abs(px - qx) for px, qx in zip(p, q)), Fraction(0, 1)) / Fraction(2, 1)
    return tv, (delta / Fraction(2, 1)) * (Fraction(1, 1) - tv)


def lecam_pinsker_floor(delta: float, kl_div: float) -> float:
    """Return Le Cam + Pinsker KL lower bound (delta / 2) * (1 - sqrt(kl / 2))."""
    if delta <= 0.0 or kl_div < 0.0:
        raise ValueError("delta > 0 and kl_div >= 0 required")
    return 0.5 * delta * (1.0 - math.sqrt(kl_div / 2.0))


def fano_error_floor(num_hypotheses: int, mutual_info: float) -> float:
    """Return symmetric Fano lower bound 1 - (I + ln 2) / ln M."""
    if num_hypotheses < 2 or mutual_info < 0.0:
        raise ValueError("num_hypotheses >= 2 and mutual_info >= 0 required")
    return 1.0 - (mutual_info + math.log(2.0)) / math.log(float(num_hypotheses))


def kl_sample_complexity_wall(c0: Fraction, kappa: Fraction, delta: Fraction) -> Fraction:
    """Return exact KL-tensorization sample wall c0 / (kappa * delta^2)."""
    if min(c0, kappa, delta) <= 0:
        raise ValueError("c0, kappa, and delta must be positive")
    return c0 / (kappa * delta * delta)
