"""Edge-case and exact-oracle tests for orthogonal gauge invariance and transfer."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.ortho_gauge import (
    direct_transfer_error_exact,
    frobenius_sq_exact,
    glu_morph_output_exact,
    is_column_centered,
    linear_cka_squared_exact,
    linear_cka_squared_via_kernels_exact,
    optimal_scalar_scale_exact,
    rmsnorm_numeric,
    transform_representation_exact,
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

    def test_optimal_scalar_scale_optimal_scale_and_pythagoras(self) -> None:
        u = [Fraction(1), Fraction(2), Fraction(2)]
        y = [Fraction(2), Fraction(6), Fraction(4)]
        s_star, min_res = optimal_scalar_scale_exact(u, y)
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

    def test_glu_morph(self) -> None:
        ffn, glu = glu_morph_output_exact(
            [[1, -2], [3, 4]], [Fraction(1, 2), Fraction(-1)], [2, 5], Fraction(3, 4)
        )
        self.assertEqual(ffn, glu)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            rmsnorm_numeric([], eps=1e-6)
        with self.assertRaises(ValueError):
            optimal_scalar_scale_exact([0, 0], [1, 2])
        with self.assertRaises(ValueError):
            glu_morph_output_exact([[1]], [0], [1], 0)

    def _centered(self, rng: random.Random, n: int, p: int) -> list[list[Fraction]]:
        cols = []
        for _ in range(p):
            c = [Fraction(rng.randint(-4, 4)) for _ in range(n - 1)]
            c.append(-sum(c, Fraction(0)))
            cols.append(c)
        return [[cols[j][i] for j in range(p)] for i in range(n)]

    def test_cka_two_derivations_agree(self) -> None:
        rng = random.Random(11)
        for _ in range(30):
            x = self._centered(rng, 5, 3)
            y = self._centered(rng, 5, 2)
            try:
                a = linear_cka_squared_exact(x, y)
            except ValueError:
                continue
            self.assertEqual(a, linear_cka_squared_via_kernels_exact(x, y))
            self.assertTrue(0 <= a <= 1)  # Cauchy-Schwarz bound (property test)

    def test_cka_invariance_exact(self) -> None:
        rng = random.Random(5)
        rots = [
            [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]],
            [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]],
            [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]],
        ]
        for _ in range(20):
            x = self._centered(rng, 4, 2)
            y = self._centered(rng, 4, 2)
            try:
                base = linear_cka_squared_exact(x, y)
            except ValueError:
                continue
            for q in rots:
                for r in rots:
                    for c, c2 in ((2, 3), (-1, Fraction(1, 7)), (5, -5)):
                        xt = transform_representation_exact(x, q, c)
                        yt = transform_representation_exact(y, r, c2)
                        self.assertEqual(linear_cka_squared_exact(xt, yt), base)

    def test_cka_one_but_direct_transfer_fails(self) -> None:
        x = [[Fraction(1)], [Fraction(-1)]]
        self.assertTrue(is_column_centered(x))
        y = transform_representation_exact(x, [[1]], -1)
        self.assertEqual(linear_cka_squared_exact(x, y), 1)
        self.assertEqual(direct_transfer_error_exact(x, y), 8)  # = 4 * ||X||_F^2
        self.assertEqual(direct_transfer_error_exact(x, y), 4 * frobenius_sq_exact(x))
        rng = random.Random(3)
        for _ in range(10):
            xr = self._centered(rng, 4, 2)
            if frobenius_sq_exact(xr) == 0:
                continue
            for c in (Fraction(1, 3), 2, 10, 1000, -7):
                yr = transform_representation_exact(xr, [[1, 0], [0, 1]], c)
                self.assertEqual(linear_cka_squared_exact(xr, yr), 1)
                self.assertEqual(
                    direct_transfer_error_exact(xr, yr),
                    (1 - Fraction(c)) ** 2 * frobenius_sq_exact(xr),
                )

    def test_cka_below_one_for_unrelated_representations(self) -> None:
        x = [[Fraction(1)], [Fraction(-1)], [Fraction(0)]]
        y = [[Fraction(1)], [Fraction(1)], [Fraction(-2)]]
        self.assertEqual(linear_cka_squared_exact(x, y), 0)  # X^T Y = 0
        y2 = [[Fraction(1)], [Fraction(0)], [Fraction(-1)]]
        # X^T Y = 1, ||X^T X|| = ||Y^T Y|| = 2, so CKA = 1/4 and CKA^2 = 1/16
        self.assertEqual(linear_cka_squared_exact(x, y2), Fraction(1, 16))

    def test_cka_validation(self) -> None:
        with self.assertRaises(ValueError):
            linear_cka_squared_exact([[1], [1]], [[1], [-1]])  # not centred
        with self.assertRaises(ValueError):
            linear_cka_squared_exact([[0], [0]], [[1], [-1]])  # zero representation
        with self.assertRaises(ValueError):
            transform_representation_exact([[1, 0]], [[1, 1], [0, 1]], 1)  # not orthogonal
        with self.assertRaises(ValueError):
            direct_transfer_error_exact([[1]], [[1, 2]])


if __name__ == "__main__":
    unittest.main()
