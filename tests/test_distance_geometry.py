"""Exact unit tests for Euclidean distance geometry and TM-score–RMSD envelopes (Entry 27)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.distance_geometry import (
    double_center_gram_exact,
    ldl_embedding_exact,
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
        # Float sanity check (not a certificate): the Lean theorem is the proof.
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


def _sqdist(p: list[int], q: list[int]) -> Fraction:
    return Fraction(sum((a - b) ** 2 for a, b in zip(p, q, strict=True)))


class SchoenbergConverseTests(unittest.TestCase):
    """Schoenberg 1935 / Young-Householder 1938: D is a squared Euclidean distance matrix
    iff the double-centred Gram matrix is positive semidefinite (negative type)."""

    def test_random_point_clouds_are_realised_exactly(self) -> None:
        rng = random.Random(20261206)
        for n, dim in [(1, 2), (2, 1), (3, 2), (4, 3), (5, 2), (6, 3), (5, 5)]:
            pts = [[rng.randint(-6, 6) for _ in range(dim)] for _ in range(n)]
            dmat = [[_sqdist(p, q) for q in pts] for p in pts]
            piv, lm = ldl_embedding_exact(dmat)
            self.assertTrue(all(d >= 0 for d in piv))
            # independent oracle: rank of the cloud bounds the number of nonzero pivots
            self.assertLessEqual(sum(1 for d in piv if d > 0), min(dim, max(n - 1, 0)))
            for i in range(n):
                for j in range(n):
                    rec = sum(piv[k] * (lm[i][k] - lm[j][k]) ** 2 for k in range(n))
                    self.assertEqual(rec, dmat[i][j])

    def test_degenerate_collinear_and_coincident(self) -> None:
        pts = [[0, 0], [1, 1], [2, 2], [2, 2]]
        dmat = [[_sqdist(p, q) for q in pts] for p in pts]
        piv, _ = ldl_embedding_exact(dmat)
        self.assertEqual(sum(1 for d in piv if d > 0), 1)
        piv0, _ = ldl_embedding_exact([[Fraction(0)] * 3 for _ in range(3)])
        self.assertTrue(all(d == 0 for d in piv0))

    def test_non_embeddable_matrices_rejected_and_have_negative_type_witness(self) -> None:
        # triangle violation d13 = 3 > d12 + d23 = 2 (in squared form 9 vs 1,1)
        bad = [[0, 1, 9], [1, 0, 1], [9, 1, 0]]
        bad_f = [[Fraction(x) for x in row] for row in bad]
        with self.assertRaises(ValueError):
            ldl_embedding_exact(bad_f)
        # brute-force negative-type witness: some zero-sum integer v with v^T D v > 0
        found = False
        for v in itertools.product(range(-2, 3), repeat=3):
            if sum(v) == 0 and sum(v[i] * v[j] * bad[i][j] for i in range(3) for j in range(3)) > 0:
                found = True
        self.assertTrue(found)
        # a metric that is not Euclidean: K_{1,3} star metric (leaves at distance 2)
        star = [[0, 1, 1, 1], [1, 0, 2, 2], [1, 2, 0, 2], [1, 2, 2, 0]]
        star_sq = [[Fraction(x * x) for x in row] for row in star]
        with self.assertRaises(ValueError):
            ldl_embedding_exact(star_sq)
        # while the zero-sum quadratic form is strictly positive for v = (-3, 1, 1, 1)
        v = (-3, 1, 1, 1)
        self.assertGreater(sum(v[i] * v[j] * star_sq[i][j] for i in range(4) for j in range(4)), 0)

    def test_negative_type_random_vectors_hold_for_embeddable(self) -> None:
        rng = random.Random(7)
        pts = [[rng.randint(-5, 5) for _ in range(3)] for _ in range(5)]
        dmat = [[_sqdist(p, q) for q in pts] for p in pts]
        for _ in range(200):
            v = [rng.randint(-4, 4) for _ in range(5)]
            v[-1] = -sum(v[:-1])
            q = sum(v[i] * v[j] * dmat[i][j] for i in range(5) for j in range(5))
            self.assertLessEqual(q, 0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            ldl_embedding_exact([])
        with self.assertRaises(ValueError):
            ldl_embedding_exact([[Fraction(1)]])  # nonzero diagonal
        with self.assertRaises(ValueError):
            ldl_embedding_exact([[Fraction(0), Fraction(1)], [Fraction(2), Fraction(0)]])


class TmProfileBruteForceTests(unittest.TestCase):
    """The envelope concerns the TM-score of one fixed deviation profile (free d0)."""

    def test_random_profiles_within_envelope_with_float_free_check(self) -> None:
        rng = random.Random(11)
        for _ in range(60):
            length = rng.randint(1, 9)
            prof = [Fraction(rng.randint(0, 20), rng.randint(1, 4)) for _ in range(length)]
            d0 = Fraction(rng.randint(1, 9), rng.randint(1, 3))
            env = tm_rmsd_envelope_exact(prof, d0)
            direct = sum(Fraction(1) / (1 + (d / d0) ** 2) for d in prof) / length
            self.assertEqual(env.tm_score, direct)
            self.assertLessEqual(env.lower_bound, direct)
            self.assertLessEqual(direct, env.upper_bound)

    def test_attainment_cases(self) -> None:
        d0 = Fraction(3)
        env = tm_rmsd_envelope_exact([Fraction(2)] * 5, d0)
        self.assertEqual(env.tm_score, env.lower_bound)
        # single outlier profile d = (sqrt(L) r, 0, ..., 0) with L = 4, r = 3 -> d_0 = 6
        env = tm_rmsd_envelope_exact([Fraction(6), Fraction(0), Fraction(0), Fraction(0)], d0)
        self.assertEqual(env.tm_score, env.upper_bound)
        # slack: heterogeneous but not extremal
        env = tm_rmsd_envelope_exact([Fraction(1), Fraction(5)], d0)
        self.assertLess(env.lower_bound, env.tm_score)
        self.assertLess(env.tm_score, env.upper_bound)


if __name__ == "__main__":
    unittest.main()
