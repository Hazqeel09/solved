"""Edge-case and exact-oracle tests for SE(3) local-frame equivariance and 2D pair bottlenecks.

Certificates are exact rational identities.  Softmax attention involves `exp`, so those checks
compare mpmath values at 60 digits and are labelled as non-certificate sanity checks; the
certificate content is the exact equality of the logits that the softmax is a function of.
"""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

import mpmath

from solved.se3_frames import (
    apply_frame_exact,
    apply_frame_inv_exact,
    compose_frames_exact,
    det_3x3_exact,
    fape_squared_terms_exact,
    ipa_global_output_mp,
    ipa_logits_exact,
    pair_monge_1d_floor_exact,
    pair_monge_linf_floor_exact,
    softmax_mp,
)

F = Fraction


def _rot(w: int, x: int, y: int, z: int) -> list[list[Fraction]]:
    """Exact rational proper rotation from an integer quaternion."""
    n = w * w + x * x + y * y + z * z
    return [
        [F(w * w + x * x - y * y - z * z, n), F(2 * (x * y - w * z), n), F(2 * (x * z + w * y), n)],
        [F(2 * (x * y + w * z), n), F(w * w - x * x + y * y - z * z, n), F(2 * (y * z - w * x), n)],
        [F(2 * (x * z - w * y), n), F(2 * (y * z + w * x), n), F(w * w - x * x - y * y + z * z, n)],
    ]


def _rand_vec(rng: random.Random, d: int = 3) -> list[Fraction]:
    return [F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(d)]


def _rand_rot(rng: random.Random) -> list[list[Fraction]]:
    while True:
        q = [rng.randint(-3, 3) for _ in range(4)]
        if any(q):
            return _rot(*q)


class SE3FramesTests(unittest.TestCase):
    def test_se3_action_composition_and_fape_invariance(self) -> None:
        # Rational orthogonal 3D rotation (90 deg around z) and reflection
        q_rot = [[0, -1, 0], [1, 0, 0], [0, 0, 1]]
        r_loc = [
            [Fraction(3, 5), Fraction(-4, 5), 0],
            [Fraction(4, 5), Fraction(3, 5), 0],
            [0, 0, 1],
        ]
        a = [Fraction(2), Fraction(-3), Fraction(5)]
        t = [Fraction(1), Fraction(4), Fraction(-2)]
        x = [Fraction(7), Fraction(-1), Fraction(3)]
        # Inverse round-trip
        self.assertEqual(apply_frame_inv_exact(r_loc, t, apply_frame_exact(r_loc, t, x)), x)
        self.assertEqual(apply_frame_exact(r_loc, t, apply_frame_inv_exact(r_loc, t, x)), x)
        # Composition law
        qr, qt_a = compose_frames_exact(q_rot, a, r_loc, t)
        self.assertEqual(
            apply_frame_exact(qr, qt_a, x),
            apply_frame_exact(q_rot, a, apply_frame_exact(r_loc, t, x)),
        )
        # Exact FAPE local coordinate invariance
        self.assertEqual(
            apply_frame_inv_exact(qr, qt_a, apply_frame_exact(q_rot, a, x)),
            apply_frame_inv_exact(r_loc, t, x),
        )

    def test_determinant_chirality_sign_flip(self) -> None:
        q_rot = [[0, -1, 0], [1, 0, 0], [0, 0, 1]]
        q_ref = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]]
        m_chiral = [[1, 2, 0], [0, 1, 3], [0, 0, 2]]
        self.assertEqual(det_3x3_exact(q_rot), Fraction(1))
        self.assertEqual(det_3x3_exact(q_ref), Fraction(-1))
        det_m = det_3x3_exact(m_chiral)
        self.assertEqual(det_m, Fraction(2))
        # Multiplying by reflection strictly negates signed volume
        ref_m = [[-m_chiral[0][j] for j in range(3)], m_chiral[1], m_chiral[2]]
        self.assertEqual(det_3x3_exact(ref_m), -det_m)

    def test_pair_monge_1d_obstruction(self) -> None:
        # 2D XOR / diagonal contact matrix [[1, 0], [0, 1]]: cross diff = 2 => floor = 1!
        m = [[1, 0], [0, 1]]
        floor = pair_monge_1d_floor_exact(m, 0, 1, 0, 1)
        self.assertEqual(floor, Fraction(1))
        # Check against best 1D additive fit f = [1/2, 1/2], g = [0, 0] -> residual = 4*(1/4) = 1 (sharp!)
        f = [Fraction(1, 2), Fraction(1, 2)]
        g = [Fraction(0), Fraction(0)]
        err = sum((m[i][j] - (f[i] + g[j])) ** 2 for i in range(2) for j in range(2))
        self.assertEqual(err, floor)
        # Pure additive matrix has floor = 0
        m_add = [[1, 3], [5, 7]]
        self.assertEqual(pair_monge_1d_floor_exact(m_add, 0, 1, 0, 1), Fraction(0))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            apply_frame_exact([[1]], [1, 2], [1])
        with self.assertRaises(ValueError):
            det_3x3_exact([[1, 0], [0, 1]])
        with self.assertRaises(ValueError):
            pair_monge_1d_floor_exact([[1]], 0, 1, 0, 0)

    def test_fape_invariance_under_independent_motions(self) -> None:
        rng = random.Random(7)
        m, n = 3, 4
        pr = [_rand_rot(rng) for _ in range(m)]
        pt = [_rand_vec(rng) for _ in range(m)]
        px = [_rand_vec(rng) for _ in range(n)]
        tr = [_rand_rot(rng) for _ in range(m)]
        tt = [_rand_vec(rng) for _ in range(m)]
        tx = [_rand_vec(rng) for _ in range(n)]
        for clamp, eps in [(F(100), F(0)), (F(3), F(1, 100)), (F(0), F(1)), (F(1, 2), F(0))]:
            base = fape_squared_terms_exact(pr, pt, px, tr, tt, tx, clamp, eps)
            q, a = _rand_rot(rng), _rand_vec(rng)
            q2, a2 = _rand_rot(rng), _rand_vec(rng)
            pr2, pt2 = [], []
            for r, t in zip(pr, pt):
                rr, tt_ = compose_frames_exact(q, a, r, t)
                pr2.append(rr)
                pt2.append(tt_)
            tr2, tt2 = [], []
            for r, t in zip(tr, tt):
                rr, tt_ = compose_frames_exact(q2, a2, r, t)
                tr2.append(rr)
                tt2.append(tt_)
            px2 = [apply_frame_exact(q, a, x) for x in px]
            tx2 = [apply_frame_exact(q2, a2, x) for x in tx]
            moved = fape_squared_terms_exact(pr2, pt2, px2, tr2, tt2, tx2, clamp, eps)
            self.assertEqual(base, moved)
            # clamp bound: every squared term is at most clamp^2
            self.assertTrue(all(v <= clamp * clamp for row in base for v in row))

    def test_fape_zero_when_prediction_equals_truth_and_validation(self) -> None:
        rng = random.Random(8)
        rots = [_rand_rot(rng) for _ in range(2)]
        trans = [_rand_vec(rng) for _ in range(2)]
        pts = [_rand_vec(rng) for _ in range(3)]
        terms = fape_squared_terms_exact(rots, trans, pts, rots, trans, pts, 10, 0)
        self.assertTrue(all(v == 0 for row in terms for v in row))
        with self.assertRaises(ValueError):
            fape_squared_terms_exact(rots, trans, pts, rots, trans, pts, -1, 0)
        with self.assertRaises(ValueError):
            fape_squared_terms_exact(rots, trans, pts, rots[:1], trans[:1], pts, 1, 0)

    def _ipa_setup(self, rng: random.Random, n: int = 3, p_pts: int = 2, c: int = 2):
        rots = [_rand_rot(rng) for _ in range(n)]
        trans = [_rand_vec(rng) for _ in range(n)]
        qs = [[F(rng.randint(-3, 3)) for _ in range(c)] for _ in range(n)]
        ks = [[F(rng.randint(-3, 3)) for _ in range(c)] for _ in range(n)]
        bias = [[F(rng.randint(-3, 3), 2) for _ in range(n)] for _ in range(n)]
        qp = [[_rand_vec(rng) for _ in range(p_pts)] for _ in range(n)]
        kp = [[_rand_vec(rng) for _ in range(p_pts)] for _ in range(n)]
        vp = [_rand_vec(rng) for _ in range(n)]
        return rots, trans, qs, ks, bias, qp, kp, vp

    def test_ipa_softmax_attention_equivariance(self) -> None:

        rng = random.Random(11)
        for trial in range(6):
            rots, trans, qs, ks, bias, qp, kp, vp = self._ipa_setup(rng)
            alpha, gamma = F(1, 3), F(1, 7)
            q, a = _rand_rot(rng), _rand_vec(rng)
            rots2, trans2 = [], []
            for r, t in zip(rots, trans):
                rr, tt = compose_frames_exact(q, a, r, t)
                rots2.append(rr)
                trans2.append(tt)
            lg = ipa_logits_exact(rots, trans, qs, ks, bias, qp, kp, alpha, gamma)
            lg2 = ipa_logits_exact(rots2, trans2, qs, ks, bias, qp, kp, alpha, gamma)
            # Certificate: the logits (hence the softmax weights) are exactly invariant.
            self.assertEqual(lg, lg2, f"trial {trial}")
            # Non-certificate numerical checks at 60 digits.
            with mpmath.workdps(60):
                for i in range(len(rots)):
                    w = softmax_mp(lg[i])
                    self.assertLess(abs(sum(w) - 1), mpmath.mpf(10) ** -50)
                    self.assertTrue(all(x > 0 for x in w))
                    o = ipa_global_output_mp(w, rots, trans, vp)
                    o2 = ipa_global_output_mp(softmax_mp(lg2[i]), rots2, trans2, vp)
                    expected = [
                        sum(
                            mpmath.mpf(q[r][k].numerator) / q[r][k].denominator * o[k]
                            for k in range(3)
                        )
                        + mpmath.mpf(a[r].numerator) / a[r].denominator
                        for r in range(3)
                    ]
                    for r in range(3):
                        self.assertLess(abs(o2[r] - expected[r]), mpmath.mpf(10) ** -40)

    def test_non_invariant_logit_is_detected(self) -> None:
        # Negative control with fixed data: the raw global x-coordinate of a point under the
        # identity frame is x0 = 1; translating by a = (1, 0, 0) gives 2, so -x0^2 changes
        # from -1 to -4. A logit built from raw global coordinates is NOT invariant, so the
        # equality check above has power.
        eye = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)]]
        zero = [F(0)] * 3
        pt = [F(1), F(0), F(0)]

        def bad_logit(rot, trans):
            g = apply_frame_exact(rot, trans, pt)
            return -g[0] * g[0]

        moved_rot, moved_trans = compose_frames_exact(eye, [F(1), F(0), F(0)], eye, zero)
        self.assertEqual(bad_logit(eye, zero), -1)
        self.assertEqual(bad_logit(moved_rot, moved_trans), -4)
        # a fixed 90-degree rotation about z also changes it: (1,0,0) -> (0,1,0), -x0^2 -> 0
        rz = [[F(0), F(-1), F(0)], [F(1), F(0), F(0)], [F(0), F(0), F(1)]]
        self.assertEqual(bad_logit(rz, zero), 0)

    def test_ipa_uniform_weights_when_logits_constant(self) -> None:
        rng = random.Random(13)
        rots, trans, qs, ks, bias, qp, kp, _ = self._ipa_setup(rng)
        zero_bias = [[F(0)] * 3 for _ in range(3)]
        lg = ipa_logits_exact(rots, trans, qs, ks, zero_bias, qp, kp, F(0), F(0))
        for row in lg:
            w = softmax_mp(row)
            with mpmath.workdps(60):
                self.assertTrue(all(abs(x - mpmath.mpf(1) / 3) < mpmath.mpf(10) ** -50 for x in w))
        with self.assertRaises(ValueError):
            ipa_logits_exact([], [], [], [], [], [], [], 1, 1)
        with self.assertRaises(ValueError):
            softmax_mp([])

    def test_monge_linf_floor_brute_force_and_attainment(self) -> None:
        grid = [F(k, 4) for k in range(-16, 17)]
        for m in ([[1, 0], [0, 1]], [[0, 3], [2, 3]], [[3, 1], [1, 3]], [[2, 2], [2, 2]]):
            delta = m[0][0] + m[1][1] - m[0][1] - m[1][0]
            floor_inf = pair_monge_linf_floor_exact(m, 0, 1, 0, 1)
            floor_l2 = pair_monge_1d_floor_exact(m, 0, 1, 0, 1)
            self.assertEqual(floor_inf, F(abs(delta), 4))
            best_inf = None
            best_l2 = None
            for f1, g0, g1 in itertools.product(grid, repeat=3):
                f = (F(0), f1)
                g = (g0, g1)
                res = [m[i][j] - (f[i] + g[j]) for i in range(2) for j in range(2)]
                linf = max(abs(r) for r in res)
                l2 = sum(r * r for r in res)
                best_inf = linf if best_inf is None else min(best_inf, linf)
                best_l2 = l2 if best_l2 is None else min(best_l2, l2)
            # no grid point beats the floor, and the floor is attained on the grid
            self.assertEqual(best_inf, floor_inf)
            self.assertEqual(best_l2, floor_l2)

    def test_monge_linf_floor_on_larger_matrix_random_fits(self) -> None:
        rng = random.Random(21)
        m = [[F(rng.randint(-5, 5)) for _ in range(4)] for _ in range(4)]
        for i1, i2, j1, j2 in [(0, 1, 0, 1), (1, 3, 0, 2), (2, 2, 1, 3), (0, 3, 3, 3)]:
            floor = pair_monge_linf_floor_exact(m, i1, i2, j1, j2)
            for _ in range(200):
                f = [F(rng.randint(-20, 20), 4) for _ in range(4)]
                g = [F(rng.randint(-20, 20), 4) for _ in range(4)]
                res = [
                    abs(m[i][j] - (f[i] + g[j]))
                    for i, j in [(i1, j1), (i2, j2), (i1, j2), (i2, j1)]
                ]
                self.assertGreaterEqual(max(res), floor)
        # coincident indices give a zero floor
        self.assertEqual(pair_monge_linf_floor_exact(m, 2, 2, 1, 3), 0)
        with self.assertRaises(ValueError):
            pair_monge_linf_floor_exact([[1]], 0, 1, 0, 0)
        with self.assertRaises(ValueError):
            pair_monge_linf_floor_exact([], 0, 0, 0, 0)

    def test_reflection_negates_triple_product_exactly(self) -> None:
        rng = random.Random(31)
        for _ in range(10):
            m = [_rand_vec(rng) for _ in range(3)]
            q = _rand_rot(rng)
            ref = [[-e for e in row] for row in q]  # det -1 improper
            qm = [[sum(ref[i][k] * m[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
            self.assertEqual(det_3x3_exact(ref), -1)
            self.assertEqual(det_3x3_exact(qm), -det_3x3_exact(m))


if __name__ == "__main__":
    unittest.main()
