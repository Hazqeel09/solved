"""Exact rational oracles for minimax duality, cyclic RPS, and 2x2 zero-sum saddles."""

from __future__ import annotations

from fractions import Fraction


def rps_payoff(
    p: tuple[Fraction, Fraction, Fraction], q: tuple[Fraction, Fraction, Fraction]
) -> Fraction:
    """Compute expected zero-sum Rock-Paper-Scissors payoff for row p vs column q."""
    p1, p2, p3 = p
    q1, q2, q3 = q
    return p1 * (q3 - q2) + p2 * (q1 - q3) + p3 * (q2 - q1)


def two_by_two_saddle(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact mixed saddle (p_star, q_star, v_star) for [[a, -b], [-c, d]]."""
    if min(a, b, c, d) <= 0:
        raise ValueError("all entries a, b, c, d must be positive")
    denom = a + b + c + d
    return (c + d) / denom, (b + d) / denom, (a * d - b * c) / denom


def nash_exploitability(u1: Fraction, u2: Fraction, br1: Fraction, br2: Fraction) -> Fraction:
    """Return exact nonnegative total exploitability (br1 - u1) + (br2 - u2)."""
    if br1 < u1 or br2 < u2:
        raise ValueError("best-response values must satisfy br >= u")
    return (br1 - u1) + (br2 - u2)
