"""Exact rational oracles for Mixture-of-Experts load balancing, token drops, and routing collapse."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def moe_aux_load_balance_loss(fractions: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    """Return (Switch L_aux = E * sum f_i^2, exact excess variance E * sum (f_i - 1/E)^2)."""
    e = len(fractions)
    if e == 0 or any(f < 0 for f in fractions) or sum(fractions, Fraction(0)) != Fraction(1):
        raise ValueError("fractions must be a non-empty probability simplex")
    l_aux = Fraction(e) * sum((f * f for f in fractions), Fraction(0))
    excess = Fraction(e) * sum(((f - Fraction(1, e)) ** 2 for f in fractions), Fraction(0))
    return l_aux, excess


def moe_token_drop_fraction(fractions: Sequence[Fraction], capacity_factor: Fraction) -> Fraction:
    """Exact total dropped token fraction sum max(0, f_i - C / E)."""
    e = len(fractions)
    if e == 0 or capacity_factor <= 0 or sum(fractions, Fraction(0)) != Fraction(1):
        raise ValueError("require non-empty simplex and capacity_factor > 0")
    cap = capacity_factor / Fraction(e)
    return sum((max(Fraction(0), f - cap) for f in fractions), Fraction(0))


def moe_collapse_collision_floor(num_experts: int, p_max: Fraction) -> Fraction:
    """Sharp Rényi-2 collision sum lower bound p_max^2 + (1 - p_max)^2 / (E - 1)."""
    if num_experts < 2 or not (0 <= p_max <= 1):
        raise ValueError("require num_experts >= 2 and p_max in [0, 1]")
    return p_max * p_max + ((1 - p_max) ** 2) / Fraction(num_experts - 1)


def topk_renormalization_l1_shift(
    probs: Sequence[Fraction], active_indices: Sequence[int]
) -> Fraction:
    """Exact L1 shift 2 * tau from retaining active_indices and renormalizing."""
    if len(probs) == 0 or any(p < 0 for p in probs) or sum(probs, Fraction(0)) != Fraction(1):
        raise ValueError("probs must be a non-empty simplex")
    active = set(active_indices)
    if any(not (0 <= i < len(probs)) for i in active):
        raise ValueError("active_indices out of range")
    kept = sum((probs[i] for i in active), Fraction(0))
    if kept <= 0:
        raise ValueError("kept probability mass must be positive")
    return 2 * (1 - kept)
