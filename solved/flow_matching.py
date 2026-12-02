"""Exact rational oracles for Benamou-Brenier kinetic action, rectified flow, and CFM equivalence."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def benamou_brenier_discrete_action(
    increments: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (discrete kinetic action N sum ||v_k||^2, ||D||^2, straightness excess)."""
    n = len(increments)
    if n == 0 or len(increments[0]) == 0:
        raise ValueError("increments must be non-empty vectors")
    dim = len(increments[0])
    if any(len(v) != dim for v in increments):
        raise ValueError("all increments must share dimension")
    disp = [sum((v[c] for v in increments), Fraction(0)) for c in range(dim)]
    disp_sq = sum((x * x for x in disp), Fraction(0))
    action = Fraction(n) * sum(
        (sum((x * x for x in v), Fraction(0)) for v in increments), Fraction(0)
    )
    mean_step = [x / Fraction(n) for x in disp]
    excess = Fraction(n) * sum(
        (
            sum(((a - b) ** 2 for a, b in zip(v, mean_step, strict=True)), Fraction(0))
            for v in increments
        ),
        Fraction(0),
    )
    return action, disp_sq, excess


def ot_crossing_penalty_1d(x0: Fraction, x1: Fraction, y0: Fraction, y1: Fraction) -> Fraction:
    """Exact quadratic crossing penalty 2 (x1 - x0)(y1 - y0) for x0 < x1 and y0 < y1."""
    if not (x0 < x1 and y0 < y1):
        raise ValueError("require x0 < x1 and y0 < y1")
    return 2 * (x1 - x0) * (y1 - y0)


def cfm_loss_decomposition(
    weights: Sequence[Fraction], targets: Sequence[Fraction], field_u: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (CFM loss sum w_i(u - v_i)^2, marginal loss (u - v_bar)^2, variance offset)."""
    if len(weights) == 0 or len(weights) != len(targets):
        raise ValueError("weights and targets must be non-empty and share length")
    if any(w < 0 for w in weights) or sum(weights, Fraction(0)) != Fraction(1):
        raise ValueError("weights must be a probability simplex")
    vbar = sum((w * v for w, v in zip(weights, targets, strict=True)), Fraction(0))
    cfm = sum((w * (field_u - v) ** 2 for w, v in zip(weights, targets, strict=True)), Fraction(0))
    fm = (field_u - vbar) ** 2
    offset = sum((w * (v - vbar) ** 2 for w, v in zip(weights, targets, strict=True)), Fraction(0))
    return cfm, fm, offset
