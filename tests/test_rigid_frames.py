"""Edge-case and exact-oracle tests for SE(3) local-frame equivariance and 2D pair bottlenecks."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.se3_frames import (
    apply_frame_exact,
    apply_frame_inv_exact,
    compose_frames_exact,
    det_3x3_exact,
    pair_monge_1d_floor_exact,
)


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


if __name__ == "__main__":
    unittest.main()
