"""Exact certificate tests for Entry 23 (Pareto & Procrustes geometry)."""

from __future__ import annotations

import math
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

        # Minkowski triangle inequality on coordinate RMSD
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


if __name__ == "__main__":
    unittest.main()
