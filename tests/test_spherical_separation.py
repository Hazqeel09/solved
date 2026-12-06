"""Tests for results/spherical-epitope-separation and solved/spherical_separation.py.

Independent oracles used here: exact brute-force minimum enclosing ball (candidate supports),
direct evaluation of distances for random centers, exhaustive vertex-cover enumeration and an
Edmonds-Karp max-flow for the bipartite LP. Finite evidence only; not a proof of any theorem.
"""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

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


class SphericalSeparationTests(unittest.TestCase):
    def test_huygens_steiner_and_pairwise_dispersion_identities(self) -> None:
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
                self.assertEqual(v, vp)

                lhs = sum((w[i] * squared_distance(pts[i], p) for i in range(n)), Fraction(0))
                rhs = squared_distance(x, p) + v
                self.assertEqual(lhs, rhs)

    def test_exact_tetrahedron_witness_and_arbitrary_radius_inseparability(self) -> None:
        verts, origin, rsq = exact_tetrahedron_witness(1)
        self.assertEqual(rsq, Fraction(3))
        self.assertEqual(barycenter(verts), origin)
        self.assertEqual(dispersion(verts), Fraction(3))
        self.assertEqual(pairwise_dispersion(verts), Fraction(3))
        for i in range(4):
            self.assertEqual(squared_distance(verts[i], origin), Fraction(3))
            for j in range(i + 1, 4):
                self.assertEqual(
                    squared_distance(verts[i], verts[j]),
                    simplex_max_pairwise_distance_sq(3, rsq),
                )
                self.assertEqual(squared_distance(verts[i], verts[j]), Fraction(8))

        self.assertTrue(
            certifies_arbitrary_radius_inseparability(
                verts, [origin], [Fraction(1, 4)] * 4, [Fraction(1)]
            )
        )

        inner_forb = [
            (Fraction(1, 2), Fraction(0), Fraction(0)),
            (Fraction(-1, 2), Fraction(0), Fraction(0)),
        ]
        self.assertTrue(
            certifies_arbitrary_radius_inseparability(
                verts, inner_forb, [Fraction(1, 4)] * 4, [Fraction(1, 2), Fraction(1, 2)]
            )
        )

        outer_forb = [
            (Fraction(3), Fraction(0), Fraction(0)),
            (Fraction(-3), Fraction(0), Fraction(0)),
        ]
        self.assertFalse(
            certifies_arbitrary_radius_inseparability(
                verts, outer_forb, [Fraction(1, 4)] * 4, [Fraction(1, 2), Fraction(1, 2)]
            )
        )

    def test_two_sided_and_forbidden_trap_obstructions_hold_against_random_balls(self) -> None:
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

            gap = two_sided_separation_gap(req, forb, rho, rho_excl)
            # float sanity check (non-certificate): the inputs are exact but the gap is a float
            self.assertLessEqual(gap, 1e-12)

            for f in forb:
                ub = forbidden_clearance_upper_bound(req, f, rho)
                # float sanity check (non-certificate)
                self.assertLessEqual(math.sqrt(float(squared_distance(f, center))), ub + 1e-12)

    def test_infeasible_two_sided_gap_positive(self) -> None:
        verts, origin, _ = exact_tetrahedron_witness(1)
        gap = two_sided_separation_gap(verts, [origin], Fraction(2), Fraction(3, 2))
        # float sanity check (non-certificate): exact value is 1/2
        self.assertTrue(math.isclose(gap, 0.5, rel_tol=0.0, abs_tol=1e-12))
        self.assertEqual(
            two_sided_separation_gap(verts, [origin], Fraction(1), Fraction(1)), math.inf
        )

    def test_bipartite_reconciliation_duality_and_star_gap(self) -> None:
        k = 5
        edges = [(0, j) for j in range(k)]
        w_left = {0: Fraction(1)}
        w_right = {j: Fraction(1) for j in range(k)}
        dual = {e: Fraction(1, k) for e in edges}
        dual_val, opt_cost = verify_bipartite_reconciliation_duality(
            edges, dual, w_left, w_right, drop_left=[0], drop_right=[]
        )
        self.assertEqual(dual_val, Fraction(1))
        self.assertEqual(opt_cost, Fraction(1))

        dual_val2, one_sided_cost = verify_bipartite_reconciliation_duality(
            edges, dual, w_left, w_right, drop_left=[], drop_right=list(range(k))
        )
        self.assertEqual(dual_val2, Fraction(1))
        self.assertEqual(one_sided_cost, Fraction(k))

    def test_proof_worked_tables(self) -> None:
        self.assertEqual(simplex_max_pairwise_distance_sq(1, 1), Fraction(4))
        self.assertEqual(simplex_max_pairwise_distance_sq(2, 1), Fraction(3))
        self.assertEqual(simplex_max_pairwise_distance_sq(3, 1), Fraction(8, 3))
        self.assertEqual(simplex_max_pairwise_distance_sq(4, 1), Fraction(5, 2))
        self.assertEqual(simplex_max_pairwise_distance_sq(5, 1), Fraction(12, 5))
        self.assertEqual(simplex_max_pairwise_distance_sq(10, 1), Fraction(11, 5))

        for scale, expected_ub in [
            (Fraction(1, 4), 1.9526),
            (Fraction(1, 2), 1.8028),
            (Fraction(1, 1), 1.0000),
        ]:
            verts, origin, _ = exact_tetrahedron_witness(scale)
            self.assertEqual(
                round(forbidden_clearance_upper_bound(verts, origin, 2), 4), expected_ub
            )

    def test_validation_errors(self) -> None:
        verts, origin, _ = exact_tetrahedron_witness(1)
        with self.assertRaises(ValueError):
            forbidden_clearance_upper_bound(verts, origin, 1)
        with self.assertRaises(ValueError):
            simplex_max_pairwise_distance_sq(0, 1)
        with self.assertRaises(ValueError):
            verify_bipartite_reconciliation_duality(
                [(0, 0)], {(0, 0): 1}, {0: 1}, {0: 1}, drop_left=[], drop_right=[]
            )
        with self.assertRaises(ValueError):
            verify_bipartite_reconciliation_duality(
                [(0, 0), (0, 1)],
                {(0, 0): 1, (0, 1): 1},
                {0: 1},
                {0: 1, 1: 1},
                drop_left=[0],
                drop_right=[],
            )


Pt = tuple[Fraction, ...]


def _d2(p: Pt, q: Pt) -> Fraction:
    return sum(((a - b) ** 2 for a, b in zip(p, q)), Fraction(0))


def _circumcenter_2d(a: Pt, b: Pt, c: Pt) -> Pt | None:
    """Exact circumcenter of three points of Q^2 (None if collinear)."""
    ax, ay = a
    bx, by = b
    cx, cy = c
    d = 2 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))
    if d == 0:
        return None
    ux = (ax**2 + ay**2) * (by - cy) + (bx**2 + by**2) * (cy - ay) + (cx**2 + cy**2) * (ay - by)
    uy = (ax**2 + ay**2) * (cx - bx) + (bx**2 + by**2) * (ax - cx) + (cx**2 + cy**2) * (bx - ax)
    return (ux / d, uy / d)


def meb_2d_bruteforce(points: list[Pt]) -> tuple[Fraction, set[Pt]]:
    """Exact minimum enclosing disk by enumerating all candidate supports (1, 2 or 3 points).

    Returns (radius^2, set of candidate centers attaining that radius^2).
    """
    cands: list[Pt] = list(points)
    for a, b in itertools.combinations(points, 2):
        cands.append(((a[0] + b[0]) / 2, (a[1] + b[1]) / 2))
    for a, b, c in itertools.combinations(points, 3):
        cc = _circumcenter_2d(a, b, c)
        if cc is not None:
            cands.append(cc)
    best: Fraction | None = None
    centers: set[Pt] = set()
    for p in cands:
        r2 = max(_d2(p, q) for q in points)
        if best is None or r2 < best:
            best, centers = r2, {p}
        elif r2 == best:
            centers.add(p)
    assert best is not None
    return best, centers


def min_weighted_cover_bruteforce(
    edges: list[tuple[int, int]], wl: dict[int, Fraction], wr: dict[int, Fraction]
) -> Fraction:
    """Exhaustive minimum-weight vertex cover of a bipartite graph."""
    left = sorted({a for a, _ in edges})
    right = sorted({b for _, b in edges})
    best: Fraction | None = None
    for ma in range(1 << len(left)):
        sa = {left[i] for i in range(len(left)) if ma >> i & 1}
        for mb in range(1 << len(right)):
            sb = {right[j] for j in range(len(right)) if mb >> j & 1}
            if all(a in sa or b in sb for a, b in edges):
                cost = sum((wl[a] for a in sa), Fraction(0)) + sum((wr[b] for b in sb), Fraction(0))
                if best is None or cost < best:
                    best = cost
    return best if best is not None else Fraction(0)


def max_packing_maxflow(
    edges: list[tuple[int, int]], wl: dict[int, Fraction], wr: dict[int, Fraction]
) -> Fraction:
    """Max of sum_e y(e) s.t. y >= 0 and vertex loads <= weights, via Edmonds-Karp max flow."""
    big = sum(wl.values(), Fraction(0)) + sum(wr.values(), Fraction(0)) + 1
    s, t = "s", "t"
    cap: dict[tuple, Fraction] = {}
    adj: dict = {}

    def add(u, v, c: Fraction) -> None:
        cap[(u, v)] = cap.get((u, v), Fraction(0)) + c
        cap.setdefault((v, u), Fraction(0))
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    for a in {a for a, _ in edges}:
        add(s, ("L", a), wl[a])
    for b in {b for _, b in edges}:
        add(("R", b), t, wr[b])
    for a, b in edges:
        add(("L", a), ("R", b), big)
    flow = Fraction(0)
    while True:
        parent = {s: None}
        queue = [s]
        for u in queue:
            for v in adj.get(u, ()):
                if v not in parent and cap[(u, v)] > 0:
                    parent[v] = u
                    queue.append(v)
        if t not in parent:
            return flow
        path = []
        v = t
        while parent[v] is not None:
            path.append((parent[v], v))
            v = parent[v]
        aug = min(cap[e] for e in path)
        for u, v in path:
            cap[(u, v)] -= aug
            cap[(v, u)] += aug
        flow += aug


class BruteForceOracleTests(unittest.TestCase):
    def test_simplex_pairwise_span_bound_against_exact_meb(self) -> None:
        rng = random.Random(7)
        for _ in range(60):
            m = rng.choice([1, 2, 3, 4])
            pts = list(
                {(Fraction(rng.randint(-6, 6)), Fraction(rng.randint(-6, 6))) for _ in range(m + 1)}
            )
            if len(pts) != m + 1:
                continue
            rho2, _ = meb_2d_bruteforce(pts)
            dmin2 = min(_d2(a, b) for a, b in itertools.combinations(pts, 2))
            self.assertLessEqual(dmin2, simplex_max_pairwise_distance_sq(m, rho2))

    def test_slack_case_isosceles_triangle_strictly_below_bound_m2(self) -> None:
        # Equilateral triangle needs irrational coordinates; use the scaled lattice check instead:
        # three collinear-free points whose MEB radius^2 r2 and min distance^2 d2 satisfy d2 <= 3 r2,
        # with equality only for the equilateral shape (approached, never exceeded).
        pts = [(Fraction(0), Fraction(0)), (Fraction(2), Fraction(0)), (Fraction(1), Fraction(2))]
        rho2, centers = meb_2d_bruteforce(pts)
        self.assertEqual(len(centers), 1)
        dmin2 = min(_d2(a, b) for a, b in itertools.combinations(pts, 2))
        self.assertLess(dmin2, Fraction(3) * rho2)

    def test_meb_center_is_unique_in_bruteforce(self) -> None:
        rng = random.Random(11)
        for _ in range(80):
            n = rng.randint(1, 6)
            pts = list(
                {(Fraction(rng.randint(-5, 5)), Fraction(rng.randint(-5, 5))) for _ in range(n)}
            )
            _, centers = meb_2d_bruteforce(pts)
            self.assertEqual(len(centers), 1, pts)

    def test_meb_degenerate_cases(self) -> None:
        one = [(Fraction(3), Fraction(-2))]
        r2, c = meb_2d_bruteforce(one)
        self.assertEqual((r2, c), (Fraction(0), {one[0]}))
        two = [(Fraction(0), Fraction(0)), (Fraction(4), Fraction(0))]
        r2, c = meb_2d_bruteforce(two)
        self.assertEqual((r2, c), (Fraction(4), {(Fraction(2), Fraction(0))}))
        collinear = [(Fraction(i), Fraction(0)) for i in range(5)]
        r2, c = meb_2d_bruteforce(collinear)
        self.assertEqual((r2, c), (Fraction(4), {(Fraction(2), Fraction(0))}))

    def test_obstruction_direct_evaluation_over_random_centers_and_radii(self) -> None:
        # Required = square vertices, forbidden = two points with the same barycenter and smaller
        # dispersion: for EVERY center p, max_R dist^2 >= min_F dist^2, so no ball (any radius)
        # can have R inside and F strictly outside.
        rng = random.Random(5)
        req = [(Fraction(a), Fraction(b)) for a in (-2, 2) for b in (-2, 2)]
        forb = [(Fraction(1), Fraction(0)), (Fraction(-1), Fraction(0))]
        wr = [Fraction(1, 4)] * 4
        wf = [Fraction(1, 2)] * 2
        self.assertTrue(certifies_arbitrary_radius_inseparability(req, forb, wr, wf))
        for _ in range(500):
            p = (Fraction(rng.randint(-40, 40), 8), Fraction(rng.randint(-40, 40), 8))
            self.assertGreaterEqual(max(_d2(p, r) for r in req), min(_d2(p, f) for f in forb))

    def test_regular_simplex_witness_all_m(self) -> None:
        for m in range(1, 8):
            n = m + 1
            s = Fraction(1)
            verts = [
                tuple(s * ((1 if k == i else 0) - Fraction(1, n)) for k in range(n))
                for i in range(n)
            ]
            rho2 = s * s * Fraction(m, n)
            origin = tuple(Fraction(0) for _ in range(n))
            for i in range(n):
                self.assertEqual(_d2(verts[i], origin), rho2)
                for j in range(i + 1, n):
                    self.assertEqual(
                        _d2(verts[i], verts[j]), simplex_max_pairwise_distance_sq(m, rho2)
                    )
            # any center other than the origin leaves some vertex strictly outside radius rho
            rng = random.Random(m)
            for _ in range(40):
                p = tuple(Fraction(rng.randint(-3, 3), 7) for _ in range(n))
                if any(p):
                    self.assertGreater(max(_d2(p, v) for v in verts), rho2)

    def test_bipartite_weak_and_strong_duality_numerically(self) -> None:
        rng = random.Random(13)
        for _ in range(60):
            nl, nr = rng.randint(1, 4), rng.randint(1, 4)
            edges = [(a, b) for a in range(nl) for b in range(nr) if rng.random() < 0.55]
            if not edges:
                continue
            wl = {a: Fraction(rng.randint(1, 5)) for a in range(nl)}
            wr = {b: Fraction(rng.randint(1, 5)) for b in range(nr)}
            cover = min_weighted_cover_bruteforce(edges, wl, wr)
            packing = max_packing_maxflow(edges, wl, wr)
            self.assertLessEqual(packing, cover)  # weak duality (Lean-proved)
            self.assertEqual(packing, cover)  # strong duality: finite evidence only

    def test_star_gap_bruteforce(self) -> None:
        for k in range(1, 7):
            edges = [(0, j) for j in range(k)]
            wl = {0: Fraction(1)}
            wr = {j: Fraction(1) for j in range(k)}
            self.assertEqual(min_weighted_cover_bruteforce(edges, wl, wr), Fraction(1))
            # one-sided: enumerate every B with A empty that covers all edges
            costs = []
            for mask in range(1 << k):
                b = {j for j in range(k) if mask >> j & 1}
                if all(j in b for _, j in edges):
                    costs.append(sum((wr[j] for j in b), Fraction(0)))
            self.assertEqual(min(costs), Fraction(k))


if __name__ == "__main__":
    unittest.main()
