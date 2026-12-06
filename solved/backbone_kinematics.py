"""Exact rational and numerical certificates for discrete backbone kinematics.

Covers necessary reachability bounds for fixed-bond-length chains, two-link cosine loop closure,
three-bond dihedral torsion reachability spans, discrete Fenchel total turning
angles, and exact dihedral lever-arm displacement bounds.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class ReachabilityCertificate:
    """Exact rational reachability interval `[r_min, r_max]` for fixed bond lengths."""

    bond_lengths: tuple[Fraction, ...]
    perimeter: Fraction
    max_bond: Fraction
    r_min: Fraction
    r_max: Fraction
    closed_loop_possible: bool


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def chain_reachability_exact(
    bond_lengths: Sequence[int | Fraction],
) -> ReachabilityCertificate:
    """Compute the reachability interval `[max(0, 2*max(b) - sum(b)), sum(b)]`.

    The Lean theorems prove that every chain lies inside ``[2*max(b) - sum(b), sum(b)]`` and that
    the upper end is always attained by a collinear chain; the lower end ``2*max(b) - sum(b)`` is
    attained (collinear) exactly when ``max(b) >= sum of the other bonds``. When no bond dominates
    the true minimum is 0 (classical) and, like every intermediate value in dimension >= 2, is
    not formalized.
    """
    if not bond_lengths:
        raise ValueError("bond_lengths must be non-empty")
    bs = tuple(_as_fraction(b) for b in bond_lengths)
    if any(b <= 0 for b in bs):
        raise ValueError("all bond lengths must be positive")
    perimeter = sum(bs, Fraction(0))
    max_b = max(bs)
    r_min = max(Fraction(0), 2 * max_b - perimeter)
    return ReachabilityCertificate(
        bond_lengths=bs,
        perimeter=perimeter,
        max_bond=max_b,
        r_min=r_min,
        r_max=perimeter,
        closed_loop_possible=(r_min == 0),
    )


def two_link_closure_cosine_exact(
    b1: int | Fraction, b2: int | Fraction, span: int | Fraction
) -> tuple[bool, Fraction]:
    """Return `(feasible, cos_theta)` for exact two-link loop closure."""
    f1 = _as_fraction(b1)
    f2 = _as_fraction(b2)
    r = _as_fraction(span)
    if f1 <= 0 or f2 <= 0:
        raise ValueError("bond lengths must be positive")
    if r < 0:
        raise ValueError("span must be non-negative")
    cos_theta = (f1 * f1 + f2 * f2 - r * r) / (2 * f1 * f2)
    feasible = abs(f1 - f2) <= r <= f1 + f2
    return feasible, cos_theta


def three_bond_dihedral_span_exact(
    b1: int | Fraction,
    b2: int | Fraction,
    b3: int | Fraction,
    cos_t1: int | Fraction,
    sin_t1: int | Fraction,
    cos_t2: int | Fraction,
    sin_t2: int | Fraction,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return `(A, B, r_cis_sq, r_trans_sq)` for a 3-bond fixed-angle chain.

    Requires rational trigonometric coordinates `cos_tk^2 + sin_tk^2 == 1` with
    `sin_tk >= 0`.
    """
    f1, f2, f3 = _as_fraction(b1), _as_fraction(b2), _as_fraction(b3)
    c1, s1 = _as_fraction(cos_t1), _as_fraction(sin_t1)
    c2, s2 = _as_fraction(cos_t2), _as_fraction(sin_t2)
    if f1 < 0 or f2 < 0 or f3 < 0:
        raise ValueError("bond lengths must be non-negative")
    if s1 < 0 or s2 < 0:
        raise ValueError("sin(theta_k) must be non-negative on [0, pi]")
    if c1 * c1 + s1 * s1 != 1 or c2 * c2 + s2 * s2 != 1:
        raise ValueError("(cos_tk, sin_tk) must lie on the unit circle")
    a_term = (f1 * s1) ** 2 + (f3 * s2) ** 2 + (f1 * c1 + f2 + f3 * c2) ** 2
    b_term = 2 * f1 * f3 * s1 * s2
    return a_term, b_term, a_term - b_term, a_term + b_term


def discrete_fenchel_turning_angle(
    steps: Sequence[Sequence[float]],
) -> tuple[float, float]:
    """Compute `(closure_norm, total_turning_angle)` for a closed polygon in R^d."""
    if len(steps) < 2:
        raise ValueError("closed polygon requires at least 2 segments")
    dim = len(steps[0])
    if dim == 0 or any(len(v) != dim for v in steps):
        raise ValueError("all step vectors must share a positive dimension")
    units: list[list[float]] = []
    closure = [0.0] * dim
    for v in steps:
        norm = math.sqrt(sum(x * x for x in v))
        if norm <= 0.0:
            raise ValueError("all step vectors must have positive length")
        units.append([x / norm for x in v])
        for j in range(dim):
            closure[j] += v[j]
    closure_norm = math.sqrt(sum(x * x for x in closure))
    total_angle = 0.0
    n = len(units)
    for i in range(n):
        u1 = units[i]
        u2 = units[(i + 1) % n]
        dot = max(-1.0, min(1.0, sum(a * b for a, b in zip(u1, u2))))
        total_angle += math.acos(dot)
    return closure_norm, total_angle


def torsion_lever_arm_displacement(r_perp_norm: float, delta_phi: float) -> tuple[float, float]:
    """Return `(exact_chord_displacement, linear_upper_bound)` under torsion `delta_phi`."""
    if r_perp_norm < 0.0:
        raise ValueError("r_perp_norm must be non-negative")
    exact = 2.0 * r_perp_norm * abs(math.sin(delta_phi / 2.0))
    linear_bound = r_perp_norm * abs(delta_phi)
    return exact, linear_bound
