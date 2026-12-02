"""Exact rational oracles for lossless speculative decoding, acceptance-TV duality, and speedup."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def speculative_acceptance_and_marginal(
    target: Sequence[Fraction], draft: Sequence[Fraction]
) -> tuple[Fraction, Fraction, list[Fraction]]:
    """Return (acceptance alpha, TV(p, q), exact reconstructed marginal distribution)."""
    if len(target) == 0 or len(target) != len(draft):
        raise ValueError("target and draft must be non-empty and share length")
    if any(p < 0 for p in target) or any(q <= 0 for q in draft):
        raise ValueError("require target >= 0 and draft > 0")
    if sum(target, Fraction(0)) != Fraction(1) or sum(draft, Fraction(0)) != Fraction(1):
        raise ValueError("target and draft must sum to 1")
    alpha = sum((min(p, q) for p, q in zip(target, draft, strict=True)), Fraction(0))
    tv = Fraction(1, 2) * sum((abs(p - q) for p, q in zip(target, draft, strict=True)), Fraction(0))
    if alpha == Fraction(1):
        reconstructed = list(draft)
    else:
        residual = [
            max(Fraction(0), p - q) / (1 - alpha) for p, q in zip(target, draft, strict=True)
        ]
        reconstructed = [
            q * min(Fraction(1), p / q) + (1 - alpha) * r
            for p, q, r in zip(target, draft, residual, strict=True)
        ]
    return alpha, tv, reconstructed


def expected_tokens_and_speedup(
    alpha: Fraction, draft_cost: Fraction, gamma: int
) -> tuple[Fraction, Fraction]:
    """Return (expected accepted tokens E[T], exact wall-clock speedup S(gamma))."""
    if not (0 <= alpha < 1) or draft_cost <= 0 or gamma < 0:
        raise ValueError("require alpha in [0, 1), draft_cost > 0, gamma >= 0")
    expected = (1 - alpha ** (gamma + 1)) / (1 - alpha)
    speedup = expected / (Fraction(gamma) * draft_cost + 1)
    return expected, speedup
