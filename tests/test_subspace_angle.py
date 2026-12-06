"""Tests for solved.subspace_angle with exact rational oracles."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.subspace_angle import (
    collinear_blowup,
    dot,
    gram_schmidt_residual,
    householder_frame,
    mahalanobis_sq,
    mat_inv,
    mat_mul,
    mat_vec,
    projector_frob_sq_direct,
    projector_frob_sq_formula,
    rank1_projector_frob_sq,
    two_donor_min_norm_sq,
    two_donor_min_norm_vector,
    whitened_cos_sq_and_sign,
)


def rand_vec(rng: random.Random, n: int) -> list[F]:
    return [F(rng.randint(-5, 5)) for _ in range(n)]


def rand_nonzero(rng: random.Random, n: int) -> list[F]:
    while True:
        v = rand_vec(rng, n)
        if any(v):
            return v


def rand_invertible(rng: random.Random, n: int) -> list[list[F]]:
    while True:
        m = [rand_vec(rng, n) for _ in range(n)]
        try:
            mat_inv(m)
            return m
        except ValueError:
            continue


class ProjectorTests(unittest.TestCase):
    def test_rank1_matches_direct_matrix(self) -> None:
        u, v = [F(3, 5), F(4, 5)], [F(1), F(0)]
        self.assertEqual(rank1_projector_frob_sq(u, v), projector_frob_sq_direct([u], [v]))
        self.assertEqual(rank1_projector_frob_sq(u, v), F(2) * (1 - F(9, 25)))

    def test_rank1_edge_cases(self) -> None:
        u = [F(3, 5), F(4, 5)]
        self.assertEqual(rank1_projector_frob_sq(u, u), 0)
        self.assertEqual(rank1_projector_frob_sq(u, [-x for x in u]), 0)  # same projector
        self.assertEqual(rank1_projector_frob_sq([F(1), F(0)], [F(0), F(1)]), 2)

    def test_frames_formula_vs_direct_randomized(self) -> None:
        rng = random.Random(20261206)
        for _ in range(60):
            n = rng.randint(2, 5)
            k = rng.randint(1, n)
            u = householder_frame(rand_nonzero(rng, n), k)
            v = householder_frame(rand_nonzero(rng, n), k)
            self.assertEqual(projector_frob_sq_formula(u, v), projector_frob_sq_direct(u, v))

    def test_equal_and_complementary_frames(self) -> None:
        n = 4
        u = householder_frame([F(1), F(2), F(0), F(1)], 2)
        self.assertEqual(projector_frob_sq_formula(u, u), 0)
        full = householder_frame([F(1), F(2), F(0), F(1)], n)
        rest = full[2:]
        # P_u + P_rest = I, orthogonal subspaces: distance^2 = 2k + 2(n-k)... = 2 * 2 for k=2
        self.assertEqual(projector_frob_sq_formula(u, rest), 4)
        self.assertEqual(projector_frob_sq_direct(u, rest), 4)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            rank1_projector_frob_sq([F(1), F(1)], [F(1), F(0)])
        with self.assertRaises(ValueError):
            projector_frob_sq_formula([[F(1), F(1)]], [[F(1), F(0)]])
        with self.assertRaises(ValueError):
            householder_frame([F(0), F(0)], 1)
        with self.assertRaises(ValueError):
            householder_frame([F(1), F(0)], 3)


class TwoDonorTests(unittest.TestCase):
    def test_min_norm_against_exhaustive_grid_and_constraints(self) -> None:
        rng = random.Random(7)
        for _ in range(30):
            n = 3
            u = householder_frame(rand_nonzero(rng, n), 1)[0]
            v = householder_frame(rand_nonzero(rng, n), 1)[0]
            c = dot(u, v)
            if c * c >= 1:
                continue
            a, b = F(rng.randint(-4, 4)), F(rng.randint(-4, 4))
            ws = two_donor_min_norm_vector(u, v, a, b)
            self.assertEqual(dot(ws, u), a)
            self.assertEqual(dot(ws, v), b)
            self.assertEqual(dot(ws, ws), two_donor_min_norm_sq(a, b, c))
            # any other solution w* + t for t in the null space of the constraints is longer:
            # null direction = cross product in R^3.
            cross = [
                u[1] * v[2] - u[2] * v[1],
                u[2] * v[0] - u[0] * v[2],
                u[0] * v[1] - u[1] * v[0],
            ]
            for t in (F(1, 3), F(-2), F(5, 7)):
                w = [x + t * y for x, y in zip(ws, cross)]
                self.assertEqual(dot(w, u), a)
                self.assertEqual(dot(w, v), b)
                self.assertGreaterEqual(dot(w, w), dot(ws, ws))
                # Pythagoras
                diff = [x - y for x, y in zip(w, ws)]
                self.assertEqual(dot(w, w), dot(ws, ws) + dot(diff, diff))

    def test_collinear_blowup(self) -> None:
        for c in (F(1, 10), F(1, 2), F(99, 100)):
            self.assertEqual(collinear_blowup(c), two_donor_min_norm_sq(F(1), F(-1), c))
            self.assertGreater(collinear_blowup(c), 2)
        self.assertGreaterEqual(collinear_blowup(F(999, 1000)), 2000)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            two_donor_min_norm_sq(F(1), F(1), F(1))
        with self.assertRaises(ValueError):
            two_donor_min_norm_sq(F(1), F(1), F(-1))
        with self.assertRaises(ValueError):
            collinear_blowup(F(1))
        with self.assertRaises(ValueError):
            collinear_blowup(F(0))
        with self.assertRaises(ValueError):
            two_donor_min_norm_vector([F(1), F(0)], [F(1), F(0)], F(1), F(1))

    def test_gram_schmidt_residual(self) -> None:
        u = [F(3, 5), F(4, 5), F(0)]
        v = [F(1), F(2), F(3)]
        perp, nsq = gram_schmidt_residual(u, v)
        self.assertEqual(dot(perp, u), 0)
        self.assertEqual(dot(v, v), dot(v, u) ** 2 + nsq)
        with self.assertRaises(ValueError):
            gram_schmidt_residual([F(1), F(1)], [F(1), F(0)])


class MahalanobisTests(unittest.TestCase):
    def test_affine_invariance_randomized(self) -> None:
        rng = random.Random(99)
        for _ in range(40):
            n = rng.randint(2, 4)
            w = rand_invertible(rng, n)
            a = rand_invertible(rng, n)
            # whitening of the transformed covariance: Q W A^{-1}, Q orthogonal (Householder)
            q = householder_frame(rand_nonzero(rng, n), n)
            q_mat = [list(col) for col in zip(*q)]
            w2 = mat_mul(q_mat, mat_mul(w, mat_inv(a)))
            # exact check that W'^T W' = (A Sigma A^T)^{-1} when Sigma^{-1} = W^T W
            wt = [list(c) for c in zip(*w)]
            sigma = mat_inv(mat_mul(wt, w))
            at = [list(c) for c in zip(*a)]
            sigma2 = mat_mul(a, mat_mul(sigma, at))
            w2t = [list(c) for c in zip(*w2)]
            self.assertEqual(mat_mul(w2t, w2), mat_inv(sigma2))
            x, z, t = rand_vec(rng, n), rand_vec(rng, n), rand_vec(rng, n)
            ax = [p + s for p, s in zip(mat_vec(a, x), t)]
            az = [p + s for p, s in zip(mat_vec(a, z), t)]
            self.assertEqual(mahalanobis_sq(w2, ax, az), mahalanobis_sq(w, x, z))
            if any(mat_vec(w, x)) and any(mat_vec(w, z)):
                self.assertEqual(
                    whitened_cos_sq_and_sign(w2, mat_vec(a, x), mat_vec(a, z)),
                    whitened_cos_sq_and_sign(w, x, z),
                )

    def test_plain_scaling_is_not_general_invariance(self) -> None:
        # A non-uniform linear map changes the Euclidean cosine: positive scaling is NOT the
        # affine invariance.  Euclidean = W = identity.
        ident = [[F(1), F(0)], [F(0), F(1)]]
        a = [[F(2), F(0)], [F(0), F(1)]]
        x, z = [F(1), F(1)], [F(1), F(-1)]
        before = whitened_cos_sq_and_sign(ident, x, z)
        after = whitened_cos_sq_and_sign(ident, mat_vec(a, x), mat_vec(a, z))
        self.assertNotEqual(before, after)
        s = F(7, 3)
        self.assertEqual(
            whitened_cos_sq_and_sign(ident, [s * p for p in x], [s * p for p in z]), before
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            mat_inv([[F(1), F(2)], [F(2), F(4)]])
        with self.assertRaises(ValueError):
            whitened_cos_sq_and_sign([[F(1)]], [F(0)], [F(1)])
        with self.assertRaises(ValueError):
            dot([F(1)], [F(1), F(2)])


if __name__ == "__main__":
    unittest.main()
