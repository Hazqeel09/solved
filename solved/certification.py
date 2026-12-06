"""Exact sample requirements for certifying a bounded violation rate.

Companion to ``results/certification-samples/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Stats/Certification.lean``.

All boundary predicates and minimal trial counts use exact ``Fraction`` arithmetic so
that exact power boundaries such as ``(1 - 1/2)^3 = 1/8`` are never affected by
floating-point rounding.
"""

from __future__ import annotations

import math
from fractions import Fraction

RationalLike = Fraction | int | str


def _as_open_unit_fraction(value: RationalLike, name: str) -> Fraction:
    """Convert ``value`` to a ``Fraction`` strictly inside ``(0, 1)``."""
    frac = Fraction(value)
    if not (Fraction(0) < frac < Fraction(1)):
        raise ValueError(f"{name} must lie in (0, 1), got {value!r}")
    return frac


def bound_holds(alpha: RationalLike, delta: RationalLike, n: int) -> bool:
    """Exact check for ``(1 - alpha)^n <= delta`` using rational arithmetic."""
    if n < 0:
        raise ValueError("n must be non-negative")
    a = _as_open_unit_fraction(alpha, "alpha")
    d = _as_open_unit_fraction(delta, "delta")
    return (Fraction(1) - a) ** n <= d


def min_trials(alpha: RationalLike, delta: RationalLike) -> int:
    """Exact least ``n >= 1`` such that ``(1 - alpha)^n <= delta``.

    Starts from ``ceil(ln(delta) / ln(1 - alpha))`` and verifies / adjusts with exact
    ``Fraction`` exponentiation so rounding cannot produce an off-by-one answer.
    """
    a = _as_open_unit_fraction(alpha, "alpha")
    d = _as_open_unit_fraction(delta, "delta")
    one_minus_a = Fraction(1) - a
    estimate = max(1, math.ceil(math.log(float(d)) / math.log(float(one_minus_a))))
    # Adjust downward if floating-point overestimated, then upward if underestimated.
    while estimate > 1 and one_minus_a ** (estimate - 1) <= d:
        estimate -= 1
    while one_minus_a**estimate > d:
        estimate += 1
    return estimate


def bernoulli_kl(a: float, b: float) -> float:
    """KL divergence ``kl(a || b)`` between ``Bernoulli(a)`` and ``Bernoulli(b)``."""
    if not 0.0 < a < 1.0 or not 0.0 < b < 1.0:
        raise ValueError("a and b must lie in (0, 1)")
    return a * math.log(a / b) + (1.0 - a) * math.log((1.0 - a) / (1.0 - b))


def detection_lower_bound_pinsker(p1: float, p2: float, delta: float) -> int:
    """Least ``n`` permitted by Theorem 3a (Pinsker) for distinguishing ``p1`` from ``p2``."""
    if not 0.0 < delta < 0.5:
        raise ValueError("delta must lie in (0, 1/2)")
    if p1 == p2:
        raise ValueError("p1 and p2 must be distinct")
    return math.ceil(2.0 * (1.0 - 2.0 * delta) ** 2 / bernoulli_kl(p1, p2))


def detection_lower_bound_bh(p1: float, p2: float, delta: float) -> int:
    """Least ``n`` permitted by Theorem 3b (Bretagnolle-Huber) for distinguishing ``p1`` vs ``p2``."""
    if not 0.0 < delta < 0.5:
        raise ValueError("delta must lie in (0, 1/2)")
    if p1 == p2:
        raise ValueError("p1 and p2 must be distinct")
    return math.ceil(math.log(1.0 / (4.0 * delta * (1.0 - delta))) / bernoulli_kl(p1, p2))


def detection_lower_bound(alpha: float, delta: float) -> int:
    """Strongest of the Pinsker and Bretagnolle-Huber lower bounds for ``alpha`` vs ``2*alpha``."""
    return max(
        detection_lower_bound_pinsker(alpha, 2.0 * alpha, delta),
        detection_lower_bound_bh(alpha, 2.0 * alpha, delta),
    )


def zero_violation_prob(p: RationalLike, n: int) -> Fraction:
    """Exact zero-violation probability ``(1 - p)^n``."""
    if n < 0:
        raise ValueError("n must be non-negative")
    pf = Fraction(p)
    if not (Fraction(0) <= pf <= Fraction(1)):
        raise ValueError(f"p must lie in [0, 1], got {p!r}")
    return (Fraction(1) - pf) ** n


def zero_violation_doubled_prob(alpha: RationalLike, delta: RationalLike) -> Fraction:
    """Exact probability ``(1 - 2*alpha)^{n*(alpha, delta)}`` of zero violations at ``p = 2*alpha``."""
    a = _as_open_unit_fraction(alpha, "alpha")
    if not a < Fraction(1, 2):
        raise ValueError("alpha must lie in (0, 1/2)")
    n = min_trials(a, delta)
    return zero_violation_prob(2 * a, n)


def zero_violation_halved_prob(alpha: RationalLike, delta: RationalLike) -> Fraction:
    """Exact probability ``(1 - alpha/2)^{n*(alpha, delta)}`` of certifying a halved rate ``alpha/2``."""
    a = _as_open_unit_fraction(alpha, "alpha")
    n = min_trials(a, delta)
    return zero_violation_prob(a / 2, n)


def log_ratio_doubled(alpha: float) -> float:
    """``r = ln(1 - 2*alpha) / ln(1 - alpha)``; Theorem 4a proves ``r > 2`` on ``(0, 1/2)``."""
    if not 0.0 < alpha < 0.5:
        raise ValueError("alpha must lie in (0, 1/2)")
    return math.log(1.0 - 2.0 * alpha) / math.log(1.0 - alpha)
