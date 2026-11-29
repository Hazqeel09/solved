"""Exact sample requirements for certifying a bounded violation rate.

Companion to ``results/certification-samples/PROOF.md``. All routines are exact-arithmetic
where possible; ``math.log`` is used only for the integer ceilings, and the boundary
predicates are tested with integer powers rather than logarithms.
"""

from __future__ import annotations

import math


def min_trials(alpha: float, delta: float) -> int:
    """Least n such that observing zero violations certifies rate <= alpha at 1 - delta.

    Returns ``ceil(ln(delta) / ln(1 - alpha))``. Raises for parameters outside (0, 1).
    """
    if not 0.0 < alpha < 1.0:
        raise ValueError(f"alpha must lie in (0, 1), got {alpha}")
    if not 0.0 < delta < 1.0:
        raise ValueError(f"delta must lie in (0, 1), got {delta}")
    return math.ceil(math.log(delta) / math.log(1.0 - alpha))


def bound_holds(alpha: float, delta: float, n: int) -> bool:
    """True when (1 - alpha)^n <= delta, evaluated without logarithms."""
    if n < 0:
        raise ValueError("n must be non-negative")
    return (1.0 - alpha) ** n <= delta


def bernoulli_kl(a: float, b: float) -> float:
    """KL divergence between Bernoulli(a) and Bernoulli(b)."""
    if not 0.0 < a < 1.0 or not 0.0 < b < 1.0:
        raise ValueError("a and b must lie in (0, 1)")
    return a * math.log(a / b) + (1.0 - a) * math.log((1.0 - a) / (1.0 - b))


def detection_lower_bound(alpha: float, delta: float) -> int:
    """Least n permitted by Theorem 3 for an (alpha, delta)-detecting test."""
    return math.ceil(2.0 * (1.0 - 2.0 * delta) ** 2 / bernoulli_kl(alpha, 2.0 * alpha))


def zero_violation_power(alpha: float, delta: float) -> float:
    """Power at p = 2*alpha of the minimal zero-violation test (Corollary 4)."""
    return (1.0 - 2.0 * alpha) ** min_trials(alpha, delta)


def log_ratio(alpha: float) -> float:
    """r = ln(1 - 2a) / ln(1 - a); Corollary 4 asserts r > 2."""
    return math.log(1.0 - 2.0 * alpha) / math.log(1.0 - alpha)
