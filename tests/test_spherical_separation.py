"""Tests for results/spherical-epitope-separation and solved/spherical_separation.py."""

from __future__ import annotations

import math
import random
from fractions import Fraction

import pytest

from solved.spherical_separation import (
    barycenter,
    certifies_arbitrary_radius_inseparability,
    dispersion,
    exact_tetrahedron_witness,
    forbidden_clearance_upper_bound,
    pairwise_dispersion,
    simplex_max_pairwise_distance_sq,
    squared_distance,
    two_sided_separation_gap,
    verify_bipartite_reconciliation_duality,
)


def test_huygens_steiner_and_pairwise_dispersion_identities() -> None:
    rng = random.Random(20261129)
    for dim in (1, 2, 3, 5):
        for _ in range(25):
            n = rng.randint(2, 6)
            pts = [
                tuple(Fraction(rng.randint(-10, 10), rng.randint(1, 5)) for _ in range(dim))
                for _ in range(n)
            ]
            raw_w = [rng.randint(-3, 10) for _ in range(n)]
            if sum(raw_w) == 0:
                raw_w[0] += 1
            w = [Fraction(v, sum(raw_w)) for v in raw_w]
            p = tuple(Fraction(rng.randint(-8, 8), 3) for _ in range(dim))

            x = barycenter(pts, w, require_nonneg=False)
            v = dispersion(pts, w, require_nonneg=False)
            vp = pairwise_dispersion(pts, w, require_nonneg=False)
            assert v == vp

            lhs = sum((w[i] * squared_distance(pts[i], p) for i in range(n)), Fraction(0))
            rhs = squared_distance(x, p) + v
            assert lhs == rhs


def test_exact_tetrahedron_witness_and_arbitrary_radius_inseparability() -> None:
    verts, origin, rsq = exact_tetrahedron_witness(1)
    assert rsq == Fraction(3)
    assert barycenter(verts) == origin
    assert dispersion(verts) == Fraction(3)
    assert pairwise_dispersion(verts) == Fraction(3)
    for i in range(4):
        assert squared_distance(verts[i], origin) == Fraction(3)
        for j in range(i + 1, 4):
            assert squared_distance(verts[i], verts[j]) == simplex_max_pairwise_distance_sq(3, rsq)
            assert squared_distance(verts[i], verts[j]) == Fraction(8)

    # Arbitrary-radius dual certificate: origin inside tetrahedron with V_F = 0 <= V_R = 3
    assert certifies_arbitrary_radius_inseparability(
        verts, [origin], [Fraction(1, 4)] * 4, [Fraction(1)]
    )

    # Also test non-trivial forbidden set sharing the same barycenter with smaller dispersion
    inner_forb = [
        (Fraction(1, 2), Fraction(0), Fraction(0)),
        (Fraction(-1, 2), Fraction(0), Fraction(0)),
    ]
    assert certifies_arbitrary_radius_inseparability(
        verts, inner_forb, [Fraction(1, 4)] * 4, [Fraction(1, 2), Fraction(1, 2)]
    )

    # Outer forbidden set with larger dispersion does NOT certify inseparability
    outer_forb = [
        (Fraction(3), Fraction(0), Fraction(0)),
        (Fraction(-3), Fraction(0), Fraction(0)),
    ]
    assert not certifies_arbitrary_radius_inseparability(
        verts, outer_forb, [Fraction(1, 4)] * 4, [Fraction(1, 2), Fraction(1, 2)]
    )


def test_two_sided_and_forbidden_trap_obstructions_hold_against_random_balls() -> None:
    rng = random.Random(101)
    for _ in range(80):
        dim = rng.choice([2, 3, 4])
        center = tuple(Fraction(rng.randint(-5, 5), 2) for _ in range(dim))
        req = [
            tuple(center[d] + Fraction(rng.randint(-4, 4), 4) for d in range(dim))
            for _ in range(rng.randint(2, 5))
        ]
        forb = [
            tuple(center[d] + Fraction(rng.randint(-8, 8), 2) for d in range(dim))
            for _ in range(rng.randint(1, 4))
        ]
        rho_sq = max(squared_distance(r, center) for r in req)
        rho = Fraction(math.ceil(math.sqrt(float(rho_sq)) * 100), 100) + Fraction(1, 100)
        rho_excl_sq = min(squared_distance(f, center) for f in forb)
        rho_excl = Fraction(math.floor(math.sqrt(float(rho_excl_sq)) * 100), 100)

        # Since `center` is a valid placement, the two-sided gap must be <= 0
        gap = two_sided_separation_gap(req, forb, rho, rho_excl)
        assert gap <= 1e-12

        # Every single forbidden point must satisfy ||f - center|| <= upper bound
        for f in forb:
            ub = forbidden_clearance_upper_bound(req, f, rho)
            assert math.sqrt(float(squared_distance(f, center))) <= ub + 1e-12


def test_infeasible_two_sided_gap_positive() -> None:
    verts, origin, _ = exact_tetrahedron_witness(1)
    # Radius rho = 2 covers the unit tetrahedron (V_R = 3), giving max clearance <= sqrt(4 - 3) = 1.
    # Demanding exclusion radius 3/2 > 1 must give strictly positive deficit 1/2.
    gap = two_sided_separation_gap(verts, [origin], Fraction(2), Fraction(3, 2))
    assert math.isclose(gap, 0.5, rel_tol=0.0, abs_tol=1e-12)
    # Radius rho = 1 has rho^2 = 1 < V_R = 3, so immediately infeasible (infinite gap).
    assert two_sided_separation_gap(verts, [origin], Fraction(1), Fraction(1)) == math.inf


def test_bipartite_reconciliation_duality_and_star_gap() -> None:
    # Star K_{1, 5}
    k = 5
    edges = [(0, j) for j in range(k)]
    w_left = {0: Fraction(1)}
    w_right = {j: Fraction(1) for j in range(k)}
    # Dual packing assigning 1/5 to each edge has total value 1, matching optimal drop A={0}, B={}
    dual = {e: Fraction(1, k) for e in edges}
    dual_val, opt_cost = verify_bipartite_reconciliation_duality(
        edges, dual, w_left, w_right, drop_left=[0], drop_right=[]
    )
    assert dual_val == Fraction(1)
    assert opt_cost == Fraction(1)

    # Forbidden-only drop has cost k = 5
    dual_val2, one_sided_cost = verify_bipartite_reconciliation_duality(
        edges, dual, w_left, w_right, drop_left=[], drop_right=list(range(k))
    )
    assert dual_val2 == Fraction(1)
    assert one_sided_cost == Fraction(k)


def test_proof_worked_tables() -> None:
    assert simplex_max_pairwise_distance_sq(1, 1) == Fraction(4)
    assert simplex_max_pairwise_distance_sq(2, 1) == Fraction(3)
    assert simplex_max_pairwise_distance_sq(3, 1) == Fraction(8, 3)
    assert simplex_max_pairwise_distance_sq(4, 1) == Fraction(5, 2)
    assert simplex_max_pairwise_distance_sq(5, 1) == Fraction(12, 5)
    assert simplex_max_pairwise_distance_sq(10, 1) == Fraction(11, 5)

    for scale, expected_ub in [
        (Fraction(1, 4), 1.9526),
        (Fraction(1, 2), 1.8028),
        (Fraction(1, 1), 1.0000),
    ]:
        verts, origin, _ = exact_tetrahedron_witness(scale)
        assert round(forbidden_clearance_upper_bound(verts, origin, 2), 4) == expected_ub


def test_validation_errors() -> None:
    verts, origin, _ = exact_tetrahedron_witness(1)
    with pytest.raises(ValueError):
        forbidden_clearance_upper_bound(verts, origin, 1)  # V = 3 > 1^2
    with pytest.raises(ValueError):
        simplex_max_pairwise_distance_sq(0, 1)
    with pytest.raises(ValueError):
        verify_bipartite_reconciliation_duality(
            [(0, 0)], {(0, 0): 1}, {0: 1}, {0: 1}, drop_left=[], drop_right=[]
        )
    with pytest.raises(ValueError):
        verify_bipartite_reconciliation_duality(
            [(0, 0), (0, 1)],
            {(0, 0): 1, (0, 1): 1},
            {0: 1},
            {0: 1, 1: 1},
            drop_left=[0],
            drop_right=[],
        )
