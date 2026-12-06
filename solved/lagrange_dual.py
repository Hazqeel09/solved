"""Exact rational oracles for Lagrangian duality on finite problems, pruning and Polyak steps."""

from __future__ import annotations

from fractions import Fraction
from typing import Callable, Sequence

Obj = Callable[[Fraction], Fraction]


def lagrangian_eval(
    obj_f: Fraction, constraints_g: Sequence[Fraction], multipliers: Sequence[Fraction]
) -> Fraction:
    """Evaluate ``f(x) + sum_i lam_i g_i(x)`` for ``lam >= 0``."""
    if len(constraints_g) != len(multipliers):
        raise ValueError("constraints_g and multipliers must have equal length")
    if any(lam < 0 for lam in multipliers):
        raise ValueError("dual multipliers must be nonnegative")
    return obj_f + sum((lam * g for lam, g in zip(multipliers, constraints_g)), Fraction(0))


def dual_value(
    points: Sequence[Fraction],
    f: Obj,
    gs: Sequence[Obj],
    multipliers: Sequence[Fraction],
) -> Fraction:
    """Dual function ``min_x L(x, lam)`` over a finite nonempty ground set (exact minimum)."""
    if not points:
        raise ValueError("ground set must be nonempty")
    return min(lagrangian_eval(f(x), [g(x) for g in gs], multipliers) for x in points)


def primal_optimum(points: Sequence[Fraction], f: Obj, gs: Sequence[Obj]) -> Fraction | None:
    """Exact primal optimum over the feasible points (``g_i <= 0``), ``None`` if infeasible."""
    vals = [f(x) for x in points if all(g(x) <= 0 for g in gs)]
    return min(vals) if vals else None


def polyak_step_update(
    x: Sequence[Fraction],
    grad: Sequence[Fraction],
    fx: Fraction,
    f_star: Fraction,
) -> tuple[list[Fraction], Fraction]:
    """Polyak step ``x - ((fx - f*) / ||g||^2) g`` and the guaranteed squared-distance drop
    ``(fx - f*)^2 / ||g||^2`` (valid when ``fx - f* <= <g, x - x*>``)."""
    if not x or len(x) != len(grad):
        raise ValueError("x and grad must be nonempty and equal length")
    if fx <= f_star:
        raise ValueError("fx must strictly exceed f_star")
    g_norm_sq = sum((g * g for g in grad), Fraction(0))
    if g_norm_sq == 0:
        raise ValueError("grad must be nonzero")
    eta = (fx - f_star) / g_norm_sq
    x_next = [xi - eta * gi for xi, gi in zip(x, grad)]
    drop = (fx - f_star) * (fx - f_star) / g_norm_sq
    return x_next, drop


def can_prune_branch(lower_bound: Fraction, incumbent_obj: Fraction) -> bool:
    """True iff ``incumbent_obj <= lower_bound`` (no strict improvement possible in the branch)."""
    return incumbent_obj <= lower_bound
