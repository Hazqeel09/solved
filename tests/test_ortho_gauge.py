"""Edge-case and exact-oracle tests for orthogonal gauge invariance and transfer."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.ortho_gauge import (
    cka_transfer_decoupling_witness_exact,
    glu_morph_output_exact,
    rmsnorm_numeric,
    scaled_procrustes_optimal_scale_exact,
    universe_pairwise_map_exact,
)


class OrthoGaugeTests(unittest.TestCase):
    def test_rmsnorm_orthogonal_equivariance(self) -> None:
        x = [3.0, -7.0]
        qx = [0.6 * x[0] - 0.8 * x[1], 0.8 * x[0] + 0.6 * x[1]]
        r_qx = rmsnorm_numeric(qx, eps=1e-5)
        r_x = rmsnorm_numeric(x, eps=1e-5)
        q_rx = [0.6 * r_x[0] - 0.8 * r_x[1], 0.8 * r_x[0] + 0.6 * r_x[1]]
        for a, b in zip(r_qx, q_rx):
            self.assertAlmostEqual(a, b, places=12)

    def test_scaled_procrustes_optimal_scale_and_pythagoras(self) -> None:
        u = [Fraction(1), Fraction(2), Fraction(2)]
        y = [Fraction(2), Fraction(6), Fraction(4)]
        s_star, min_res = scaled_procrustes_optimal_scale_exact(u, y)
        self.assertEqual(s_star, Fraction(22, 9))
        u_sq = sum(a * a for a in u)
        for s in (Fraction(0), Fraction(1), Fraction(3), Fraction(9, 22)):
            res_s = sum((s * a - b) ** 2 for a, b in zip(u, y))
            self.assertEqual(res_s, min_res + (s - s_star) ** 2 * u_sq)
            self.assertGreaterEqual(res_s, min_res)

    def test_universe_cycle_consistency(self) -> None:
        o_a = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        o_b = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
        o_c = [[Fraction(5, 13), Fraction(-12, 13)], [Fraction(12, 13), Fraction(5, 13)]]
        t_aa = universe_pairwise_map_exact(o_a, o_a)
        self.assertEqual(t_aa, o_a)
        t_ab = universe_pairwise_map_exact(o_a, o_b)
        t_bc = universe_pairwise_map_exact(o_b, o_c)
        t_ac = universe_pairwise_map_exact(o_a, o_c)
        prod = [
            [sum(t_bc[i][k] * t_ab[k][j] for k in range(2)) for j in range(2)] for i in range(2)
        ]
        self.assertEqual(prod, t_ac)

    def test_glu_morph_and_cka_decoupling(self) -> None:
        ffn, glu = glu_morph_output_exact(
            [[1, -2], [3, 4]], [Fraction(1, 2), Fraction(-1)], [2, 5], Fraction(3, 4)
        )
        self.assertEqual(ffn, glu)
        cos_sim, task_prod = cka_transfer_decoupling_witness_exact(99)
        self.assertEqual(cos_sim, Fraction(98, 100))
        self.assertEqual(task_prod, Fraction(-1))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            rmsnorm_numeric([], eps=1e-6)
        with self.assertRaises(ValueError):
            scaled_procrustes_optimal_scale_exact([0, 0], [1, 2])
        with self.assertRaises(ValueError):
            glu_morph_output_exact([[1]], [0], [1], 0)
        with self.assertRaises(ValueError):
            cka_transfer_decoupling_witness_exact(0)


if __name__ == "__main__":
    unittest.main()
