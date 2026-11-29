"""Exact Euclidean spherical-separation obstructions and bipartite reconciliation duality.

Companion to ``results/spherical-epitope-separation/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Geometry/SphericalSeparation.lean``.

All vector, barycenter, dispersion, pairwise-span, and bipartite dual-packing routines
use exact ``fractions.Fraction`` arithmetic.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from typing import TypeVar

A = TypeVar("A")
B = TypeVar("B")
Point = tuple[Fraction, ...]


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def to_point(coords: Sequence[Fraction | int | float | str]) -> Point:
    """Convert a sequence of coordinates into an exact rational point."""
    pt = tuple(_to_fraction("coord", c) for c in coords)
    if not pt:
        raise ValueError("point must have at least one coordinate")
    return pt


def _check_same_dim(points: Sequence[Point]) -> int:
    if not points:
        raise ValueError("at least one point is required")
    dim = len(points[0])
    if any(len(p) != dim for p in points):
        raise ValueError("all points must have the same dimension")
    return dim


def _check_weights(
    n: int,
    weights: Sequence[Fraction | int | float | str] | None,
    *,
    require_nonneg: bool = True,
) -> list[Fraction]:
    if weights is None:
        return [Fraction(1, n) for _ in range(n)]
    if len(weights) != n:
        raise ValueError(f"expected {n} weights, got {len(weights)}")
    wf = [_to_fraction("weight", w) for w in weights]
    if require_nonneg and any(w < 0 for w in wf):
        raise ValueError("weights must be non-negative")
    if sum(wf, Fraction(0)) != Fraction(1):
        raise ValueError(f"weights must sum to 1, got {sum(wf, Fraction(0))}")
    return wf


def squared_distance(
    p: Sequence[Fraction | int | float | str], q: Sequence[Fraction | int | float | str]
) -> Fraction:
    """Exact squared Euclidean distance ``||p - q||^2``."""
    pp = to_point(p)
    qq = to_point(q)
    if len(pp) != len(qq):
        raise ValueError("points must have the same dimension")
    return sum(((a - b) ** 2 for a, b in zip(pp, qq)), Fraction(0))


def barycenter(
    points: Sequence[Sequence[Fraction | int | float | str]],
    weights: Sequence[Fraction | int | float | str] | None = None,
    *,
    require_nonneg: bool = True,
) -> Point:
    """Exact weighted barycenter ``x_w = sum_i w_i * r_i``."""
    pts = [to_point(p) for p in points]
    dim = _check_same_dim(pts)
    wf = _check_weights(len(pts), weights, require_nonneg=require_nonneg)
    return tuple(sum((wf[i] * pts[i][d] for i in range(len(pts))), Fraction(0)) for d in range(dim))


def dispersion(
    points: Sequence[Sequence[Fraction | int | float | str]],
    weights: Sequence[Fraction | int | float | str] | None = None,
    *,
    require_nonneg: bool = True,
) -> Fraction:
    """Exact weighted squared dispersion ``V_w(R) = sum_i w_i * ||r_i - x_w||^2``."""
    pts = [to_point(p) for p in points]
    _check_same_dim(pts)
    wf = _check_weights(len(pts), weights, require_nonneg=require_nonneg)
    x = barycenter(pts, wf, require_nonneg=require_nonneg)
    return sum((wf[i] * squared_distance(pts[i], x) for i in range(len(pts))), Fraction(0))


def pairwise_dispersion(
    points: Sequence[Sequence[Fraction | int | float | str]],
    weights: Sequence[Fraction | int | float | str] | None = None,
    *,
    require_nonneg: bool = True,
) -> Fraction:
    """Exact pairwise formula ``(1/2) * sum_{i,j} w_i * w_j * ||r_i - r_j||^2`` (Theorem 1b)."""
    pts = [to_point(p) for p in points]
    _check_same_dim(pts)
    wf = _check_weights(len(pts), weights, require_nonneg=require_nonneg)
    total = Fraction(0)
    for i, pi in enumerate(pts):
        for j, pj in enumerate(pts):
            total += wf[i] * wf[j] * squared_distance(pi, pj)
    return total / 2


def certifies_arbitrary_radius_inseparability(
    required: Sequence[Sequence[Fraction | int | float | str]],
    forbidden: Sequence[Sequence[Fraction | int | float | str]],
    w_required: Sequence[Fraction | int | float | str],
    w_forbidden: Sequence[Fraction | int | float | str],
) -> bool:
    """Verify Theorem 2a dual certificate: ``x_R == x_F`` and ``V_F <= V_R``."""
    req = [to_point(p) for p in required]
    forb = [to_point(p) for p in forbidden]
    if _check_same_dim(req) != _check_same_dim(forb):
        raise ValueError("required and forbidden points must have the same dimension")
    wr = _check_weights(len(req), w_required, require_nonneg=True)
    wf = _check_weights(len(forb), w_forbidden, require_nonneg=True)
    return barycenter(req, wr) == barycenter(forb, wf) and dispersion(forb, wf) <= dispersion(
        req, wr
    )


def forbidden_clearance_upper_bound(
    required: Sequence[Sequence[Fraction | int | float | str]],
    forbidden_point: Sequence[Fraction | int | float | str],
    radius: Fraction | int | float | str,
    weights: Sequence[Fraction | int | float | str] | None = None,
) -> float:
    """Theorem 2c upper bound ``||f - x_w|| + sqrt(rho^2 - V_w(R))`` on ``||f - p||``.

    Raises ``ValueError`` if ``V_w(R) > rho^2`` (meaning no ball of radius ``rho`` covers ``R``).
    """
    req = [to_point(p) for p in required]
    f = to_point(forbidden_point)
    if _check_same_dim(req) != len(f):
        raise ValueError("forbidden point must match required point dimension")
    rho = _to_fraction("radius", radius)
    if rho < 0:
        raise ValueError(f"radius must be non-negative, got {rho}")
    wf = _check_weights(len(req), weights, require_nonneg=True)
    x = barycenter(req, wf)
    v_r = dispersion(req, wf)
    slack_sq = rho * rho - v_r
    if slack_sq < 0:
        raise ValueError(
            f"required set is infeasible for radius {rho}: dispersion {v_r} > {rho * rho}"
        )
    return math.sqrt(float(squared_distance(f, x))) + math.sqrt(float(slack_sq))


def two_sided_separation_gap(
    required: Sequence[Sequence[Fraction | int | float | str]],
    forbidden: Sequence[Sequence[Fraction | int | float | str]],
    radius: Fraction | int | float | str,
    exclusion_radius: Fraction | int | float | str,
    w_required: Sequence[Fraction | int | float | str] | None = None,
    w_forbidden: Sequence[Fraction | int | float | str] | None = None,
) -> float:
    """Theorem 2b deficit ``sqrt(max(0, rho_excl^2 - V_F)) - (||x_F - x_R|| + sqrt(rho^2 - V_R))``.

    A strictly positive value certifies that no center ``p`` can cover ``R`` within ``radius``
    while clearing ``F`` by ``exclusion_radius``.
    """
    req = [to_point(p) for p in required]
    forb = [to_point(p) for p in forbidden]
    if _check_same_dim(req) != _check_same_dim(forb):
        raise ValueError("required and forbidden points must have the same dimension")
    rho = _to_fraction("radius", radius)
    rho_excl = _to_fraction("exclusion_radius", exclusion_radius)
    if rho < 0 or rho_excl < 0:
        raise ValueError("radii must be non-negative")
    wr = _check_weights(len(req), w_required, require_nonneg=True)
    wf = _check_weights(len(forb), w_forbidden, require_nonneg=True)
    v_r = dispersion(req, wr)
    v_f = dispersion(forb, wf)
    if v_r > rho * rho:
        return math.inf
    lhs = math.sqrt(max(0.0, float(rho_excl * rho_excl - v_f)))
    dist_bary = math.sqrt(float(squared_distance(barycenter(forb, wf), barycenter(req, wr))))
    rhs = dist_bary + math.sqrt(float(rho * rho - v_r))
    return lhs - rhs


def simplex_max_pairwise_distance_sq(m: int, radius_sq: Fraction | int | float | str) -> Fraction:
    """Theorem 3a sharp bound ``(2 * (m + 1) / m) * rho^2`` on minimum pairwise squared distance of ``m + 1`` points."""
    mi = int(m)
    if mi < 1:
        raise ValueError(f"m must be at least 1, got {mi}")
    r2 = _to_fraction("radius_sq", radius_sq)
    if r2 < 0:
        raise ValueError(f"radius_sq must be non-negative, got {r2}")
    return Fraction(2 * (mi + 1), mi) * r2


def exact_tetrahedron_witness(
    scale: Fraction | int | float | str = 1,
) -> tuple[list[Point], Point, Fraction]:
    """Exact rational regular tetrahedron in ``Q^3`` with circumcenter at the origin.

    Returns ``(vertices, centroid, circumradius_sq)`` where ``vertices`` lie on the sphere
    of squared radius ``3 * scale^2``, every pairwise squared distance equals ``8 * scale^2``
    (attaining Theorem 3a for ``m = 3``), and every vertex lies at distance ``sqrt(3) * scale``
    from ``centroid = (0, 0, 0)``.
    """
    s = _to_fraction("scale", scale)
    if s <= 0:
        raise ValueError(f"scale must be positive, got {s}")
    verts = [
        (s, s, s),
        (s, -s, -s),
        (-s, s, -s),
        (-s, -s, s),
    ]
    origin = (Fraction(0), Fraction(0), Fraction(0))
    return verts, origin, Fraction(3) * s * s


def verify_bipartite_reconciliation_duality(
    edges: Iterable[tuple[A, B]],
    dual_packing: Mapping[tuple[A, B], Fraction | int],
    w_left: Mapping[A, Fraction | int],
    w_right: Mapping[B, Fraction | int],
    drop_left: Iterable[A],
    drop_right: Iterable[B],
) -> tuple[Fraction, Fraction]:
    """Verify Theorem 5a weak duality and return ``(dual_value, primal_cost)``.

    Checks that ``dual_packing`` is non-negative and respects vertex capacities on ``drop_left``
    and ``drop_right``, that ``(drop_left, drop_right)`` covers every edge, and returns the exact
    dual packing sum and primal drop cost (guaranteeing ``dual_value <= primal_cost``).
    """
    edge_set = set(edges)
    a_set = set(drop_left)
    b_set = set(drop_right)
    for a, b in edge_set:
        if a not in a_set and b not in b_set:
            raise ValueError(f"conflict edge {(a, b)!r} is uncovered by drop sets")
    y = {e: _to_fraction("y", dual_packing.get(e, 0)) for e in edge_set}
    if any(val < 0 for val in y.values()):
        raise ValueError("dual packing values must be non-negative")
    wl = {a: _to_fraction("w_left", w_left[a]) for a in a_set}
    wr = {b: _to_fraction("w_right", w_right[b]) for b in b_set}
    for a in a_set:
        load = sum((y[e] for e in edge_set if e[0] == a), Fraction(0))
        if load > wl[a]:
            raise ValueError(f"left capacity violated at {a!r}: {load} > {wl[a]}")
    for b in b_set:
        load = sum((y[e] for e in edge_set if e[1] == b), Fraction(0))
        if load > wr[b]:
            raise ValueError(f"right capacity violated at {b!r}: {load} > {wr[b]}")
    dual_val = sum(y.values(), Fraction(0))
    primal_cost = sum(wl.values(), Fraction(0)) + sum(wr.values(), Fraction(0))
    return dual_val, primal_cost
