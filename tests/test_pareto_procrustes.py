"""Exact certificate tests for Entry 23 (Pareto & Procrustes geometry)."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.pareto_procrustes import (
    chebychev_objective,
    chebychev_weights,
    even_n_drmsd_attainment,
    hypervolume_2d,
    hypervolume_2d_improvement_formula,
    is_strictly_pareto,
    linear_scalarization_gap,
    pairwise_disp_variance_sq,
    regular_tetrahedron,
    so3_trace_identity_check,
    sq_norm,
    tetrahedron_mirror_rmsd_sq,
    weighted_centroid,
    weighted_drmsd_sq_float,
    weighted_rmsd_sq,
)


class ParetoProcrustesTests(unittest.TestCase):
    def test_linear_scalarization_blindness_and_phase_transition(self) -> None:
        for t in [Fraction(3, 5), Fraction(3, 4), Fraction(9, 10)]:
            for w1 in [Fraction(1, 10), Fraction(1, 1), Fraction(7, 3)]:
                for w2 in [Fraction(1, 5), Fraction(1, 1), Fraction(11, 4)]:
                    res = linear_scalarization_gap(t, w1, w2)
                    self.assertEqual(res["gap"], res["identity_rhs"])
                    self.assertGreaterEqual(res["gap"], res["lower_bound"])
                    self.assertGreater(res["gap"], 0)
                    self.assertLess(res["best_corner_val"], res["linear_val_mid"])
        # Exact phase transition at t = 1/2 and convex side t < 1/2
        for t in [Fraction(1, 2), Fraction(1, 3), Fraction(1, 10)]:
            res = linear_scalarization_gap(t, 1, 1)
            self.assertEqual(res["gap"], res["identity_rhs"])
            self.assertLessEqual(res["linear_val_mid"], res["best_corner_val"])

    def test_chebychev_completeness_and_augmented_strict_pareto(self) -> None:
        # Non-convex 3-point bi-objective front plus a weakly dominated duplicate
        front = [
            (Fraction(0), Fraction(1)),
            (Fraction(3, 4), Fraction(3, 4)),
            (Fraction(1), Fraction(0)),
            (Fraction(3, 4), Fraction(1)),  # weakly dominated by (0, 1) and (3/4, 3/4)
        ]
        utopia = (Fraction(-1), Fraction(-1))
        self.assertTrue(is_strictly_pareto(front, 1))
        self.assertFalse(is_strictly_pareto(front, 3))

        # Inverse-margin weights recover non-convex (3/4, 3/4) with Chebychev value 1
        w = chebychev_weights(front[1], utopia)
        self.assertEqual(chebychev_objective(front[1], utopia, w), Fraction(1))
        for idx, pt in enumerate(front):
            val = chebychev_objective(pt, utopia, w)
            self.assertGreaterEqual(val, Fraction(1))
            if idx != 1:
                self.assertGreater(val, Fraction(1))

        # Quantitative augmentation threshold epsilon <= gamma / m
        gamma = min(
            chebychev_objective(pt, utopia, w) - Fraction(1)
            for idx, pt in enumerate(front)
            if idx != 1
        )
        self.assertGreater(gamma, 0)
        eps_max = gamma / 2
        val_star = chebychev_objective(front[1], utopia, w, epsilon=eps_max)
        for idx, pt in enumerate(front):
            if idx != 1:
                self.assertLess(val_star, chebychev_objective(pt, utopia, w, epsilon=eps_max))

        # Weakly dominated point (3/4, 1) can NEVER minimize augmented Chebychev for any w>0, eps>0
        w_weak = chebychev_weights(front[3], utopia)
        self.assertEqual(chebychev_objective(front[3], utopia, w_weak), Fraction(1))
        self.assertLess(
            chebychev_objective(front[1], utopia, w_weak, epsilon=Fraction(1, 100)),
            chebychev_objective(front[3], utopia, w_weak, epsilon=Fraction(1, 100)),
        )

    def test_hypervolume_2d_monotonicity_and_insertion(self) -> None:
        front = [
            (Fraction(1), Fraction(8)),
            (Fraction(3), Fraction(5)),
            (Fraction(6), Fraction(2)),
        ]
        ref = (Fraction(10), Fraction(10))
        hv = hypervolume_2d(front, ref)
        self.assertEqual(hv, Fraction(2 * 2 + 3 * 5 + 4 * 8))
        # Bounding box ceiling
        self.assertLessEqual(hv, (ref[0] - front[0][0]) * (ref[1] - front[-1][1]))

        # Single-point improvement exact identity (both interior j=1 and boundary j=0)
        for j, (an, bn) in [(0, (Fraction(1, 2), Fraction(7))), (1, (Fraction(2), Fraction(4)))]:
            updated = list(front)
            updated[j] = (an, bn)
            actual_gain = hypervolume_2d(updated, ref) - hv
            formula_gain = hypervolume_2d_improvement_formula(front, ref, j, an, bn)
            self.assertEqual(actual_gain, formula_gain)
            self.assertGreater(actual_gain, 0)

        # Non-dominated insertion gain = (nextX - a*) * (b_j - b*)
        a_star, b_star = Fraction(4), Fraction(3)
        inserted = [front[0], front[1], (a_star, b_star), front[2]]
        insert_gain = hypervolume_2d(inserted, ref) - hv
        expected_gain = (front[2][0] - a_star) * (front[1][1] - b_star)
        self.assertEqual(insert_gain, expected_gain)
        self.assertGreater(insert_gain, 0)

    def test_centroid_pythagorean_and_rmsd_triangle(self) -> None:
        w = [Fraction(1, 5), Fraction(3, 10), Fraction(1, 2)]
        x = [
            [Fraction(1), Fraction(2), Fraction(-1)],
            [Fraction(0), Fraction(4), Fraction(2)],
            [Fraction(-2), Fraction(1), Fraction(3)],
        ]
        y = [
            [Fraction(-1), Fraction(0), Fraction(1)],
            [Fraction(2), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(-1), Fraction(2)],
        ]
        z = [
            [Fraction(2), Fraction(-1), Fraction(0)],
            [Fraction(-1), Fraction(3), Fraction(1)],
            [Fraction(1), Fraction(2), Fraction(-2)],
        ]
        cx = weighted_centroid(w, x)
        cy = weighted_centroid(w, y)
        xc = [[a - b for a, b in zip(pt, cx, strict=True)] for pt in x]
        yc = [[a - b for a, b in zip(pt, cy, strict=True)] for pt in y]
        centered_rmsd2 = weighted_rmsd_sq(w, xc, yc)

        for t in [
            [Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(3), Fraction(-2), Fraction(5, 2)],
            [a - b for a, b in zip(cx, cy, strict=True)],
        ]:
            y_shifted = [[a + b for a, b in zip(pt, t, strict=True)] for pt in y]
            lhs = weighted_rmsd_sq(w, x, y_shifted)
            shift_err = [ti - (cxi - cyi) for ti, cxi, cyi in zip(t, cx, cy, strict=True)]
            rhs = centered_rmsd2 + sq_norm(shift_err)
            self.assertEqual(lhs, rhs)
            self.assertGreaterEqual(lhs, centered_rmsd2)

        # Minkowski triangle inequality on coordinate RMSD (float sanity check, not a certificate)
        r_xz = math.sqrt(float(weighted_rmsd_sq(w, x, z)))
        r_xy = math.sqrt(float(weighted_rmsd_sq(w, x, y)))
        r_yz = math.sqrt(float(weighted_rmsd_sq(w, y, z)))
        self.assertLessEqual(r_xz, r_xy + r_yz + 1e-12)

    def test_drmsd_sqrt2_defect_even_n_and_3d_chiral_gap(self) -> None:
        # 1. Exact pairwise displacement variance identity & sqrt(2) bound
        w = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
        x = [
            [Fraction(1), Fraction(0), Fraction(2)],
            [Fraction(-1), Fraction(3), Fraction(1)],
            [Fraction(2), Fraction(-1), Fraction(0)],
        ]
        y = [
            [Fraction(0), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(-1)],
            [Fraction(-1), Fraction(2), Fraction(1)],
        ]
        var_sq = pairwise_disp_variance_sq(w, x, y)
        rmsd2 = weighted_rmsd_sq(w, x, y)
        cx = weighted_centroid(w, x)
        cy = weighted_centroid(w, y)
        cen_diff_sq = sq_norm([a - b for a, b in zip(cx, cy, strict=True)])
        self.assertEqual(var_sq, 2 * rmsd2 - 2 * cen_diff_sq)

        drmsd2_f = weighted_drmsd_sq_float(w, x, y)
        self.assertLessEqual(drmsd2_f, float(var_sq) + 1e-12)
        self.assertLessEqual(math.sqrt(drmsd2_f), math.sqrt(2.0) * math.sqrt(float(rmsd2)) + 1e-12)

        # 2. Exact attainment for every even N = 2k (k = 1..6)
        for k in range(1, 7):
            cert = even_n_drmsd_attainment(k)
            self.assertEqual(cert["rmsd_sq"], Fraction(1))
            self.assertEqual(cert["drmsd_sq"], Fraction(2))
            self.assertEqual(cert["drmsd_offdiag_sq"], cert["expected_offdiag_ratio"])

        # 3. 3D Regular Tetrahedron Chiral Blindness + Rational SO(3) Rotations
        tet = regular_tetrahedron(Fraction(3, 2))
        mir = [[-c for c in p] for p in tet]
        # Zero dRMSD identically
        self.assertAlmostEqual(
            weighted_drmsd_sq_float([Fraction(1, 4)] * 4, tet, mir), 0.0, places=15
        )
        # Rational SO(3) test rotations (including optimal 180-deg rotation & Pythagorean triple rotations)
        rational_so3 = [
            # Identity: trace = 3 -> RMSD^2 = 12 r^2
            [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            # Optimal 180-degree rotation diag(1, -1, -1): trace = -1 -> RMSD^2 = 4 r^2
            [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
            # 3-4-5 rotation about z-axis: trace = 1 + 6/5 = 11/5
            [[Fraction(3, 5), Fraction(-4, 5), 0], [Fraction(4, 5), Fraction(3, 5), 0], [0, 0, 1]],
            # General rational SO(3) matrix from unit quaternion (1, 2, 2, 0) / 3 -> entries / 9
            [
                [Fraction(1, 9), Fraction(8, 9), Fraction(4, 9)],
                [Fraction(8, 9), Fraction(1, 9), Fraction(-4, 9)],
                [Fraction(-4, 9), Fraction(4, 9), Fraction(-7, 9)],
            ],
        ]
        r = Fraction(3, 2)
        for rot in rational_so3:
            check = so3_trace_identity_check(rot)
            self.assertEqual(check["det"], Fraction(1))
            self.assertEqual(check["lhs"], check["rhs"])
            self.assertGreaterEqual(check["trace"], Fraction(-1))
            for tvec in [(0, 0, 0), (Fraction(1, 2), Fraction(-1, 3), Fraction(2))]:
                rmsd_sq_val = tetrahedron_mirror_rmsd_sq(r, rot, tvec)
                expected = (6 + 2 * check["trace"]) * (r**2) + sq_norm(tvec)
                self.assertEqual(rmsd_sq_val, expected)
                self.assertGreaterEqual(rmsd_sq_val, 4 * (r**2))
        # Exact attainment at R0 = diag(1, -1, -1), t = 0
        self.assertEqual(
            tetrahedron_mirror_rmsd_sq(r, [[1, 0, 0], [0, -1, 0], [0, 0, -1]], (0, 0, 0)),
            4 * (r**2),
        )

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            chebychev_weights([1, 2], [1, 0])
        with self.assertRaises(ValueError):
            chebychev_objective([1, 2], [0, 0], [0, 1])
        with self.assertRaises(ValueError):
            hypervolume_2d([(2, 5), (1, 6)], (10, 10))
        with self.assertRaises(ValueError):
            weighted_centroid([Fraction(1, 2), Fraction(1, 3)], [[0], [1]])
        with self.assertRaises(ValueError):
            even_n_drmsd_attainment(0)
        with self.assertRaises(ValueError):
            regular_tetrahedron(0)
        with self.assertRaises(TypeError):
            linear_scalarization_gap(0.75, 1, 1)  # type: ignore[arg-type]


def _quat_rotation(a: int, b: int, c: int, d: int) -> list[list[Fraction]]:
    """Exact rational SO(3) matrix of the (nonzero) quaternion a + bi + cj + dk."""
    n = a * a + b * b + c * c + d * d
    return [
        [
            Fraction(a * a + b * b - c * c - d * d, n),
            Fraction(2 * (b * c - a * d), n),
            Fraction(2 * (b * d + a * c), n),
        ],
        [
            Fraction(2 * (b * c + a * d), n),
            Fraction(a * a - b * b + c * c - d * d, n),
            Fraction(2 * (c * d - a * b), n),
        ],
        [
            Fraction(2 * (b * d - a * c), n),
            Fraction(2 * (c * d + a * b), n),
            Fraction(a * a - b * b - c * c + d * d, n),
        ],
    ]


class IndependentOracleTests(unittest.TestCase):
    def test_three_point_front_by_direct_scalarization(self) -> None:
        # Direct evaluation of w.f(x) on the three points; no use of the gap formula.
        weights = [Fraction(k, 8) for k in range(1, 41)]
        for t in [Fraction(k, 20) for k in range(1, 20)]:
            front = [(Fraction(0), Fraction(1)), (t, t), (Fraction(1), Fraction(0))]
            self.assertTrue(is_strictly_pareto(front, 1))
            reachable = False
            for w1 in weights:
                for w2 in weights:
                    vals = [w1 * a + w2 * b for a, b in front]
                    if vals[1] <= min(vals):
                        reachable = True
            if t > Fraction(1, 2):
                self.assertFalse(reachable, t)
            else:
                self.assertTrue(reachable, t)
                vals = [a + b for a, b in front]
                self.assertLessEqual(vals[1], min(vals))

    def test_phase_transition_boundary_is_a_tie(self) -> None:
        t = Fraction(1, 2)
        front = [(Fraction(0), Fraction(1)), (t, t), (Fraction(1), Fraction(0))]
        vals = [a + b for a, b in front]
        self.assertEqual(vals, [1, 1, 1])

    def test_hypervolume_matches_unit_cell_count(self) -> None:
        rng = random.Random(5)
        for _ in range(25):
            k = rng.randint(1, 5)
            xs = sorted(rng.sample(range(0, 9), k))
            ys = sorted(rng.sample(range(0, 9), k), reverse=True)
            front = [(x, y) for x, y in zip(xs, ys, strict=True)]
            ref = (10, 10)
            cells = sum(
                1
                for cx in range(10)
                for cy in range(10)
                if any(a <= cx and b <= cy for a, b in front)
            )
            self.assertEqual(hypervolume_2d(front, ref), cells)

    def test_tetrahedron_chirality_by_rotation_search(self) -> None:
        r = Fraction(3, 2)
        tet = regular_tetrahedron(r)
        # dRMSD(X, -X) = 0 : all pairwise squared distances agree
        for i in range(4):
            for j in range(4):
                self.assertEqual(
                    sq_norm([a - b for a, b in zip(tet[i], tet[j], strict=True)]),
                    sq_norm([-a + b for a, b in zip(tet[i], tet[j], strict=True)]),
                )
        floor = 4 * r * r
        best = None
        rng = random.Random(99)
        quats = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
        quats += [tuple(rng.randint(-5, 5) for _ in range(4)) for _ in range(300)]
        for q in quats:
            if q == (0, 0, 0, 0):
                continue
            rot = _quat_rotation(*q)
            val = tetrahedron_mirror_rmsd_sq(r, rot)
            self.assertGreaterEqual(val, floor)
            best = val if best is None else min(best, val)
        # attained by the half-turn diag(1,-1,-1) (quaternion i)
        self.assertEqual(tetrahedron_mirror_rmsd_sq(r, _quat_rotation(0, 1, 0, 0)), floor)
        self.assertEqual(best, floor)
        # an improper map would give 0: the mirror image is reachable only by reflection
        refl = [[-1, 0, 0], [0, -1, 0], [0, 0, -1]]
        self.assertEqual(tetrahedron_mirror_rmsd_sq(r, refl), 0)

    def test_drmsd_ceiling_random_clouds_under_random_rotations(self) -> None:
        # Float sanity check (not a certificate): dRMSD <= sqrt(2) * RMSD for every superposition.
        rng = random.Random(314)
        for _ in range(60):
            n = rng.randint(2, 7)
            x = [[Fraction(rng.randint(-9, 9)) for _ in range(3)] for _ in range(n)]
            y = [[Fraction(rng.randint(-9, 9)) for _ in range(3)] for _ in range(n)]
            quat = tuple(rng.randint(-4, 4) for _ in range(4))
            if quat == (0, 0, 0, 0):
                continue
            rot = _quat_rotation(*quat)
            ry = [[sum(rot[i][j] * p[j] for j in range(3)) for i in range(3)] for p in y]
            w = [Fraction(1, n)] * n
            rmsd_sq = float(weighted_rmsd_sq(w, x, ry))
            dsq = 0.0
            for i in range(n):
                for j in range(n):
                    dx = math.sqrt(float(sq_norm([a - b for a, b in zip(x[i], x[j], strict=True)])))
                    dy = math.sqrt(float(sq_norm([a - b for a, b in zip(y[i], y[j], strict=True)])))
                    dsq += (dx - dy) ** 2 / (n * n)
            self.assertLessEqual(dsq, 2 * rmsd_sq + 1e-9)

    def test_even_n_attainment_by_direct_pair_sum(self) -> None:
        for k in range(1, 7):
            n = 2 * k
            x = [0] * k + [2] * k
            y = [1] * n
            rmsd_sq = Fraction(sum((a - b) ** 2 for a, b in zip(x, y, strict=True)), n)
            dsq = Fraction(
                sum((abs(x[i] - x[j]) - abs(y[i] - y[j])) ** 2 for i in range(n) for j in range(n)),
                n * n,
            )
            self.assertEqual(dsq, 2 * rmsd_sq)

    def test_odd_n_is_strictly_below_the_sqrt2_ceiling_for_this_witness(self) -> None:
        # Honest boundary: the two-valued witness does not attain the ceiling for odd N.
        for n in (3, 5, 7):
            k = n // 2
            x = [0] * k + [2] * (n - k)
            y = [1] * n
            rmsd_sq = Fraction(sum((a - b) ** 2 for a, b in zip(x, y, strict=True)), n)
            dsq = Fraction(
                sum((abs(x[i] - x[j]) - abs(y[i] - y[j])) ** 2 for i in range(n) for j in range(n)),
                n * n,
            )
            self.assertLess(dsq, 2 * rmsd_sq)


def _union_area(
    points: list[tuple[Fraction, Fraction]], ref: tuple[Fraction, Fraction]
) -> Fraction:
    """True dominated area (minimization): union of rectangles [a, r1] x [b, r2]."""
    xs = sorted({p[0] for p in points} | {ref[0]})
    total = Fraction(0)
    for left, right in zip(xs, xs[1:], strict=False):
        active = [p[1] for p in points if p[0] <= left]
        if active:
            total += (right - left) * (ref[1] - min(active))
    return total


class OrderBreakingReplacementTests(unittest.TestCase):
    def test_strip_sum_gain_differs_from_true_area_when_order_breaks(self) -> None:
        front = [(Fraction(0), Fraction(1)), (Fraction(1, 2), Fraction(1, 2))]
        ref = (Fraction(1), Fraction(2))
        self.assertEqual(hypervolume_2d(front, ref), Fraction(5, 4))
        self.assertEqual(_union_area(front, ref), Fraction(5, 4))
        new = (Fraction(-1), Fraction(1, 2))
        formula = hypervolume_2d_improvement_formula(front, ref, 1, *new)
        self.assertEqual(formula, Fraction(3, 4))
        true_gain = _union_area([front[0], new], ref) - _union_area(front, ref)
        self.assertEqual(true_gain, Fraction(7, 4))
        self.assertNotEqual(formula, true_gain)

    def test_formula_matches_true_area_when_updated_front_stays_sorted(self) -> None:
        rng = random.Random(77)
        for _ in range(60):
            k = rng.randint(1, 5)
            xs = sorted(rng.sample(range(0, 20), k))
            ys = sorted(rng.sample(range(0, 20), k), reverse=True)
            front = [(Fraction(x), Fraction(y)) for x, y in zip(xs, ys, strict=True)]
            ref = (Fraction(25), Fraction(25))
            j = rng.randrange(k)
            lo_a = front[j - 1][0] if j > 0 else Fraction(-5)
            hi_b = front[j + 1][1] if j + 1 < k else Fraction(-5)
            a_new = rng.choice([x for x in range(int(lo_a) + 1, xs[j] + 1)])
            b_new = rng.choice([y for y in range(int(hi_b) + 1, ys[j] + 1)])
            new = (Fraction(a_new), Fraction(b_new))
            updated = list(front)
            updated[j] = new
            true_gain = _union_area(updated, ref) - _union_area(front, ref)
            self.assertEqual(hypervolume_2d_improvement_formula(front, ref, j, *new), true_gain)
            self.assertEqual(hypervolume_2d(front, ref), _union_area(front, ref))


if __name__ == "__main__":
    unittest.main()
