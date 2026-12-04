"""Exact rational oracles for Lagrangian duality, complementary slackness, and Polyak steps."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def lagrangian_eval(
    obj_f: Fraction, constraints_g: Sequence[Fraction], multipliers: Sequence[Fraction]
) -> Fraction:
    """Evaluate exact Lagrangian f(x) + sum(lam_i * g_i(x))."""
    if len(constraints_g) != len(multipliers):
        raise ValueError("constraints_g and multipliers must have equal length")
    if any(lam < 0 for lam in multipliers):
        raise ValueError("dual multipliers must be nonnegative")
    return obj_f + sum(lam * g for lam, g in zip(multipliers, constraints_g))


def polyak_step_update(
    x: Sequence[Fraction],
    grad: Sequence[Fraction],
    fx: Fraction,
    f_star: Fraction,
) -> tuple[list[Fraction], Fraction]:
    """Compute exact Polyak step x_next = x - ((fx - f*) / ||g||^2) g and squared drop."""
    if not x or len(x) != len(grad):
        raise ValueError("x and grad must be nonempty and equal length")
    if fx <= f_star:
        raise ValueError("fx must strictly exceed f_star")
    g_norm_sq = sum(g * g for g in grad)
    if g_norm_sq == 0:
        raise ValueError("grad must be nonzero")
    eta = (fx - f_star) / g_norm_sq
    x_next = [xi - eta * gi for xi, gi in zip(x, grad)]
    drop = (fx - f_star) * (fx - f_star) / g_norm_sq
    return x_next, drop


def can_prune_branch(lower_bound: Fraction, incumbent_obj: Fraction) -> bool:
    """Return True iff branch lower bound guarantees no strict improvement over incumbent."""
    return incumbent_obj <= lower_bound
