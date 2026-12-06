"""Exact rational oracles for finite flow-matching / rectified-flow identities.

Scope: finite-dimensional identities (kinetic-energy floor for fixed endpoints, weighted
bias-variance decomposition, 1D sorted matching, conditional loss decomposition). Nothing here
simulates ODE flows, the marginal flow-matching vector field, or reflow.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from itertools import permutations

Vector = Sequence[Fraction]


def _dot(a: Vector, b: Vector) -> Fraction:
    return sum((x * y for x, y in zip(a, b, strict=True)), Fraction(0))


def _check_vectors(vectors: Sequence[Vector]) -> int:
    if len(vectors) == 0 or len(vectors[0]) == 0:
        raise ValueError("need at least one non-empty vector")
    dim = len(vectors[0])
    if any(len(v) != dim for v in vectors):
        raise ValueError("all vectors must share dimension")
    return dim


def _check_weights(weights: Sequence[Fraction], count: int) -> None:
    if len(weights) != count or count == 0:
        raise ValueError("weights must match the vectors and be non-empty")
    if any(w < 0 for w in weights) or sum(weights, Fraction(0)) != 1:
        raise ValueError("weights must be a probability vector")


def discrete_kinetic_action(increments: Sequence[Vector]) -> tuple[Fraction, Fraction, Fraction]:
    """Return (N sum ||v_k||^2, ||D||^2, N sum ||v_k - D/N||^2) with D = sum v_k.

    The first equals the sum of the other two; it is >= ||D||^2 with equality iff all
    increments are equal.
    """
    dim = _check_vectors(increments)
    n = len(increments)
    disp = [sum((v[c] for v in increments), Fraction(0)) for c in range(dim)]
    mean_step = [x / n for x in disp]
    action = n * sum((_dot(v, v) for v in increments), Fraction(0))
    excess = n * sum(
        (
            _dot(d, d)
            for d in ([a - b for a, b in zip(v, mean_step, strict=True)] for v in increments)
        ),
        Fraction(0),
    )
    return action, _dot(disp, disp), excess


def conditional_mean_decomposition(
    weights: Sequence[Fraction], vectors: Sequence[Vector]
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (sum w_i ||v_i||^2, ||vbar||^2, sum w_i ||v_i - vbar||^2) for vbar = sum w_i v_i."""
    dim = _check_vectors(vectors)
    _check_weights(weights, len(vectors))
    vbar = [
        sum((w * v[c] for w, v in zip(weights, vectors, strict=True)), Fraction(0))
        for c in range(dim)
    ]
    total = sum((w * _dot(v, v) for w, v in zip(weights, vectors, strict=True)), Fraction(0))
    var = sum(
        (
            w * _dot(d, d)
            for w, d in zip(
                weights,
                ([a - b for a, b in zip(v, vbar, strict=True)] for v in vectors),
                strict=True,
            )
        ),
        Fraction(0),
    )
    return total, _dot(vbar, vbar), var


def crossing_penalty_1d(x0: Fraction, x1: Fraction, y0: Fraction, y1: Fraction) -> Fraction:
    """Cost(crossing pairing) - cost(monotone pairing) = 2 (x1 - x0)(y1 - y0), x0 < x1, y0 < y1."""
    if not (x0 < x1 and y0 < y1):
        raise ValueError("require x0 < x1 and y0 < y1")
    return 2 * (x1 - x0) * (y1 - y0)


def matching_cost_1d(
    xs: Sequence[Fraction], ys: Sequence[Fraction], perm: Sequence[int]
) -> Fraction:
    """Quadratic cost sum (x_i - y_perm[i])^2 of a pairing."""
    if len(xs) != len(ys) or sorted(perm) != list(range(len(xs))):
        raise ValueError("xs, ys must have equal length and perm must be a permutation")
    return sum(((xs[i] - ys[p]) ** 2 for i, p in enumerate(perm)), Fraction(0))


def optimal_matching_cost_1d(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    """Brute-force minimum over all permutations (independent of the sorted-matching claim)."""
    if len(xs) != len(ys) or len(xs) == 0 or len(xs) > 8:
        raise ValueError("need equal-length non-empty inputs of size at most 8")
    return min(matching_cost_1d(xs, ys, p) for p in permutations(range(len(xs))))


def sorted_matching_cost_1d(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    """Cost of pairing the k-th smallest x with the k-th smallest y."""
    if len(xs) != len(ys) or len(xs) == 0:
        raise ValueError("need equal-length non-empty inputs")
    return sum(((a - b) ** 2 for a, b in zip(sorted(xs), sorted(ys), strict=True)), Fraction(0))


def conditional_loss(
    weights: Sequence[Fraction], targets: Sequence[Vector], field_u: Vector
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (sum w_i ||u - v_i||^2, ||u - vbar||^2, sum w_i ||v_i - vbar||^2)."""
    dim = _check_vectors(targets)
    _check_weights(weights, len(targets))
    if len(field_u) != dim:
        raise ValueError("field_u must have the same dimension as the targets")
    vbar = [
        sum((w * v[c] for w, v in zip(weights, targets, strict=True)), Fraction(0))
        for c in range(dim)
    ]
    diff = lambda a, b: [x - y for x, y in zip(a, b, strict=True)]  # noqa: E731
    cfm = sum(
        (
            w * _dot(diff(field_u, v), diff(field_u, v))
            for w, v in zip(weights, targets, strict=True)
        ),
        Fraction(0),
    )
    fm = _dot(diff(field_u, vbar), diff(field_u, vbar))
    off = sum(
        (w * _dot(diff(v, vbar), diff(v, vbar)) for w, v in zip(weights, targets, strict=True)),
        Fraction(0),
    )
    return cfm, fm, off


def jensen_gap(weights: Sequence[Fraction], values: Sequence[Fraction], cost) -> Fraction:
    """sum w_i c(v_i) - c(sum w_i v_i) for a scalar cost; nonnegative when c is convex."""
    if len(values) == 0:
        raise ValueError("need at least one value")
    _check_weights(weights, len(values))
    vbar = sum((w * v for w, v in zip(weights, values, strict=True)), Fraction(0))
    return sum((w * cost(v) for w, v in zip(weights, values, strict=True)), Fraction(0)) - cost(
        vbar
    )


def mean_velocity_error_1d(
    velocities: Sequence[Fraction], v0: Fraction
) -> tuple[Fraction, Fraction]:
    """Return (|mean(v) - v0|, mean(|v_k - v0|)) for scalar velocities; first <= second."""
    if len(velocities) == 0:
        raise ValueError("need at least one velocity")
    n = len(velocities)
    return abs(sum(velocities, Fraction(0)) / n - v0), sum(
        (abs(v - v0) for v in velocities), Fraction(0)
    ) / n
