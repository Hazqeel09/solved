"""Exact unit tests for Euclidean distance geometry and TM-score–RMSD envelopes (Entry 27)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.distance_geometry import (
    double_center_gram_exact,
    rg_superposition_floor_float,
    tm_rmsd_envelope_exact,
    triangle_repair_exact,
)


class DistanceGeometryTests(unittest.TestCase):
    def test_schoenberg_gram_reconstruction_and_trace_identity(self) -> None:
        pts = [
            (Fraction(0), Fraction(0)),
            (Fraction(3), Fraction(0)),
            (Fraction(0), Fraction(4)),
            (Fraction(1), Fraction(2)),
        ]
        n = len(pts)
        cx = sum(p[0] for p in pts) / n
        cy = sum(p[1] for p in pts) / n
        centered = [(p[0] - cx, p[1] - cy) for p in pts]
        dist_sq = [
            [(pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2 for j in range(n)]
            for i in range(n)
        ]
        gram = double_center_gram_exact(dist_sq)
        for i in range(n):
            for j in range(n):
                expected = centered[i][0] * centered[j][0] + centered[i][1] * centered[j][1]
                self.assertEqual(gram[i][j], expected)
        # Exact trace identity: sum_{i,j} D_ij = 2 n * sum_i ||y_i||^2
        total_d = sum(sum(row) for row in dist_sq)
        trace_g = sum(gram[i][i] for i in range(n))
        self.assertEqual(total_d, 2 * n * trace_g)
        # Negative-type check on zero-sum vector
        v = [Fraction(2), Fraction(-1), Fraction(-3), Fraction(2)]
        self.assertEqual(sum(v), 0)
        quad_d = sum(v[i] * v[j] * dist_sq[i][j] for i in range(n) for j in range(n))
        vx = sum(v[i] * pts[i][0] for i in range(n))
        vy = sum(v[i] * pts[i][1] for i in range(n))
        self.assertEqual(quad_d, -2 * (vx**2 + vy**2))
        self.assertLessEqual(quad_d, 0)

    def test_triangle_repair_exact_floors_and_attainment(self) -> None:
        d12, d23, d13 = Fraction(2), Fraction(3), Fraction(8)
        rep = triangle_repair_exact(d12, d23, d13)
        self.assertEqual(rep.deficit, Fraction(3))
        self.assertEqual(rep.l2_sq_floor, Fraction(3))
        self.assertEqual(rep.linf_floor, Fraction(1))
        r12, r23, r13 = rep.repaired_triple
        self.assertEqual(r13, r12 + r23)
        self.assertEqual((r12 - d12) ** 2 + (r23 - d23) ** 2 + (r13 - d13) ** 2, rep.l2_sq_floor)
        self.assertEqual(max(abs(r12 - d12), abs(r23 - d23), abs(r13 - d13)), rep.linf_floor)

        # Any other triangle-consistent triple strictly exceeds l2_sq_floor
        for cand in [
            (Fraction(5), Fraction(3), Fraction(8)),
            (Fraction(2), Fraction(6), Fraction(8)),
        ]:
            l2_sq = (cand[0] - d12) ** 2 + (cand[1] - d23) ** 2 + (cand[2] - d13) ** 2
            linf = max(abs(cand[0] - d12), abs(cand[1] - d23), abs(cand[2] - d13))
            self.assertGreater(l2_sq, rep.l2_sq_floor)
            self.assertGreaterEqual(linf, rep.linf_floor)

    def test_tm_score_rmsd_two_sided_envelope_and_outlier_blindness(self) -> None:
        d0 = Fraction(5)
        # Uniform profile attains exact lower bound
        unif = tm_rmsd_envelope_exact([Fraction(3), Fraction(3), Fraction(3), Fraction(3)], d0)
        self.assertEqual(unif.tm_score, unif.lower_bound)
        self.assertLess(unif.tm_score, unif.upper_bound)

        # Single-outlier profile attains exact upper bound (RMSD = 3, L = 4 => single outlier d = 6)
        outlier = tm_rmsd_envelope_exact([Fraction(6), Fraction(0), Fraction(0), Fraction(0)], d0)
        self.assertEqual(outlier.rmsd_sq, unif.rmsd_sq)
        self.assertEqual(outlier.tm_score, outlier.upper_bound)
        self.assertGreater(outlier.tm_score, Fraction(3, 4))

        # Arbitrary mixed profile lies strictly inside (lower, upper)
        mixed = tm_rmsd_envelope_exact([Fraction(1), Fraction(2), Fraction(4), Fraction(7)], d0)
        self.assertGreater(mixed.tm_score, mixed.lower_bound)
        self.assertLess(mixed.tm_score, mixed.upper_bound)

    def test_rg_superposition_floor(self) -> None:
        w = [0.25, 0.25, 0.25, 0.25]
        x = [(1.0, 0.0, 0.0), (-1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, -1.0, 0.0)]
        y = [(3.0, 0.0, 0.0), (-3.0, 0.0, 0.0), (0.0, 3.0, 0.0), (0.0, -3.0, 0.0)]
        rg_x, rg_y, floor = rg_superposition_floor_float(w, x, y)
        self.assertAlmostEqual(rg_x, 1.0, places=14)
        self.assertAlmostEqual(rg_y, 3.0, places=14)
        self.assertAlmostEqual(floor, 2.0, places=14)
        # Test arbitrary rotation in SO(3) around z-axis
        for theta in [0.0, 0.7, math.pi / 2, math.pi]:
            c, s = math.cos(theta), math.sin(theta)
            y_rot = [(c * p[0] - s * p[1], s * p[0] + c * p[1], p[2]) for p in y]
            rmsd = math.sqrt(
                sum(
                    wi * sum((a - b) ** 2 for a, b in zip(px, py, strict=True))
                    for wi, px, py in zip(w, x, y_rot, strict=True)
                )
            )
            self.assertGreaterEqual(rmsd + 1e-12, floor)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            double_center_gram_exact([])
        with self.assertRaises(ValueError):
            triangle_repair_exact(Fraction(2), Fraction(3), Fraction(5))
        with self.assertRaises(ValueError):
            tm_rmsd_envelope_exact([], Fraction(5))
        with self.assertRaises(ValueError):
            tm_rmsd_envelope_exact([Fraction(-1)], Fraction(5))


if __name__ == "__main__":
    unittest.main()
