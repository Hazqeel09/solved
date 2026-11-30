"""Edge-case and exact-oracle tests for ridge optimality, Sherman-Morrison, OBS, and capacity."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.ridge_capacity import (
    _mat_mul,
    effective_df_exact,
    obs_pruning_certificate_exact,
    rank_capacity_tail_floor_exact,
    ridge_objective_exact,
    sherman_morrison_update_exact,
)


class RidgeCapacityTests(unittest.TestCase):
    def test_ridge_normal_global_optimality_and_quadratic_excess(self) -> None:
        # X = [[1, 0], [0, 2], [1, 2]], y = [1, 2, 5], lam = 1
        # X^T X + I = [[3, 2], [2, 9]], X^T y = [6, 14]
        # det = 27 - 4 = 23 => w_hat = (54 - 28)/23, (42 - 12)/23 = (26/23, 30/23)
        x = [[1, 0], [0, 2], [1, 2]]
        y = [1, 2, 5]
        w_hat = [Fraction(26, 23), Fraction(30, 23)]
        j_opt = ridge_objective_exact(x, y, w_hat, 1)
        # Perturbed weights w = [1, 1] obey exact quadratic excess
        w_alt = [Fraction(1), Fraction(1)]
        j_alt = ridge_objective_exact(x, y, w_alt, 1)
        dw = [a - b for a, b in zip(w_alt, w_hat)]
        excess_data = sum(
            (sum(x[i][j] * dw[j] for j in range(2)) ** 2 for i in range(3)), Fraction(0)
        )
        excess_reg = sum((d * d for d in dw), Fraction(0))
        self.assertEqual(j_alt, j_opt + excess_data + excess_reg)
        self.assertGreater(j_alt, j_opt)

    def test_sherman_morrison_exact_two_sided_inverse(self) -> None:
        # A = [[2, 1], [1, 3]], det = 5, Ainv = [[3/5, -1/5], [-1/5, 2/5]]
        a = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)]]
        a_inv = [[Fraction(3, 5), Fraction(-1, 5)], [Fraction(-1, 5), Fraction(2, 5)]]
        u = [Fraction(1), Fraction(2)]
        v = [Fraction(3), Fraction(-1)]
        s = Fraction(2)
        denom, b_inv = sherman_morrison_update_exact(a_inv, u, v, s)
        self.assertNotEqual(denom, 0)
        b = [[a[i][j] + s * u[i] * v[j] for j in range(2)] for i in range(2)]
        ident = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        self.assertEqual(_mat_mul(b, b_inv), ident)
        self.assertEqual(_mat_mul(b_inv, b), ident)

    def test_effective_df_monotonicity_and_bounds(self) -> None:
        s2 = [Fraction(9), Fraction(4), Fraction(1), Fraction(0)]
        df1 = effective_df_exact(s2, Fraction(1))
        df2 = effective_df_exact(s2, Fraction(4))
        self.assertGreaterEqual(df2, 0)
        self.assertLessEqual(df2, df1)
        self.assertLessEqual(df1, Fraction(len(s2)))

    def test_obs_quadratic_pruning_global_optimality(self) -> None:
        # Positive-definite H = [[4, 2], [2, 3]], det = 8, Hinv = [[3/8, -1/4], [-1/4, 1/2]]
        h = [[Fraction(4), Fraction(2)], [Fraction(2), Fraction(3)]]
        h_inv = [[Fraction(3, 8), Fraction(-1, 4)], [Fraction(-1, 4), Fraction(1, 2)]]
        weights = [Fraction(3), Fraction(5)]
        cert = obs_pruning_certificate_exact(h_inv, weights, prune_index=0)
        self.assertEqual(cert.delta_weights[0], -weights[0])
        # Verify exact (1/2) delta^T H delta == min_loss_increase
        d = cert.delta_weights
        quad = sum(h[i][j] * d[i] * d[j] for i in range(2) for j in range(2)) / 2
        self.assertEqual(quad, cert.min_loss_increase)
        self.assertEqual(cert.min_loss_increase, Fraction(9) / (2 * Fraction(3, 8)))
        # Compare against naive zero-compensation pruning (OBD): strictly worse!
        d_obd = (-weights[0], Fraction(0))
        quad_obd = sum(h[i][j] * d_obd[i] * d_obd[j] for i in range(2) for j in range(2)) / 2
        self.assertGreater(quad_obd, cert.min_loss_increase)

    def test_rank_capacity_floor(self) -> None:
        svs = [Fraction(5), Fraction(3), Fraction(2), Fraction(1)]
        self.assertEqual(rank_capacity_tail_floor_exact(svs, 0), Fraction(39))
        self.assertEqual(rank_capacity_tail_floor_exact(svs, 2), Fraction(5))
        self.assertEqual(rank_capacity_tail_floor_exact(svs, 4), Fraction(0))
        self.assertEqual(rank_capacity_tail_floor_exact(svs, 10), Fraction(0))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            ridge_objective_exact([], [], [], 1)
        with self.assertRaises(ValueError):
            sherman_morrison_update_exact([[1]], [1], [1], scale=-1)
        with self.assertRaises(ValueError):
            effective_df_exact([1], 0)
        with self.assertRaises(ValueError):
            obs_pruning_certificate_exact([[0]], [1], 0)
        with self.assertRaises(ValueError):
            rank_capacity_tail_floor_exact([-1], 0)


if __name__ == "__main__":
    unittest.main()
