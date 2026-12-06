"""Edge-case and exact-oracle tests for attention geometry barriers."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.attention_geometry import (
    apply_attention_exact,
    dobrushin_contraction_coeff_exact,
    dobrushin_overlap_exact,
    identity_residual_exact,
    iterated_collapse_certificate_exact,
    linear_attention_identity_floor_exact,
    log_sum_exp_sandwich_numeric,
    matrix_product_exact,
    matrix_rank_exact,
    token_diameter_exact,
    window_truncation_certificate_exact,
)


class AttentionGeometryTests(unittest.TestCase):
    def test_window_truncation_exact_tv_and_renormalization(self) -> None:
        p = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
        eta, l1, q = window_truncation_certificate_exact(p, [0, 1])
        self.assertEqual(eta, Fraction(1, 4))
        self.assertEqual(l1, Fraction(1, 2))  # exact 2 * eta
        self.assertEqual(sum(q), Fraction(1))
        self.assertEqual(q, [Fraction(2, 3), Fraction(1, 3), Fraction(0), Fraction(0)])
        # Full window gives zero error
        eta0, l10, q0 = window_truncation_certificate_exact(p, [0, 1, 2, 3])
        self.assertEqual(eta0, Fraction(0))
        self.assertEqual(l10, Fraction(0))
        self.assertEqual(q0, p)

    def test_log_sum_exp_sandwich_and_lipschitz(self) -> None:
        z = [-2.0, 1.5, 3.0, 0.5]
        m, lse, hi = log_sum_exp_sandwich_numeric(z)
        self.assertLessEqual(m, lse)
        self.assertLessEqual(lse, hi + 1e-12)
        # Equal logits attain exact upper bound max + log n
        m_eq, lse_eq, hi_eq = log_sum_exp_sandwich_numeric([2.0, 2.0, 2.0, 2.0])
        self.assertAlmostEqual(lse_eq, 2.0 + math.log(4), places=12)
        self.assertAlmostEqual(lse_eq, hi_eq, places=12)
        # 1-Lipschitz in l_inf
        z2 = [v + 0.25 if i % 2 == 0 else v - 0.25 for i, v in enumerate(z)]
        _, lse2, _ = log_sum_exp_sandwich_numeric(z2)
        self.assertLessEqual(abs(lse2 - lse), 0.25 + 1e-12)

    def test_dobrushin_contraction_coefficient(self) -> None:
        # Uniform attention collapses diameter to 0 in 1 step (coeff = 0)
        u = [[Fraction(1, 3)] * 3 for _ in range(3)]
        self.assertEqual(dobrushin_contraction_coeff_exact(u), Fraction(0))
        # Identity attention preserves diameter (coeff = 1)
        ident = [[1, 0], [0, 1]]
        self.assertEqual(dobrushin_contraction_coeff_exact(ident), Fraction(1))
        # Mixed attention [[3/4, 1/4], [1/4, 3/4]]: overlap = 1/2 => coeff = 1/2
        mixed = [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 4), Fraction(3, 4)]]
        self.assertEqual(dobrushin_contraction_coeff_exact(mixed), Fraction(1, 2))

    def test_linear_attention_rank_wall(self) -> None:
        self.assertEqual(linear_attention_identity_floor_exact(128, 64), Fraction(64))
        self.assertEqual(linear_attention_identity_floor_exact(64, 64), Fraction(0))
        self.assertEqual(linear_attention_identity_floor_exact(32, 64), Fraction(0))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            window_truncation_certificate_exact([Fraction(1, 2), Fraction(1, 2)], [])
        with self.assertRaises(ValueError):
            log_sum_exp_sandwich_numeric([])
        with self.assertRaises(ValueError):
            dobrushin_contraction_coeff_exact([[Fraction(1, 2), Fraction(1, 4)], [1, 0]])
        with self.assertRaises(ValueError):
            linear_attention_identity_floor_exact(0, 4)

    def _random_stochastic(self, rng: random.Random, n: int) -> list[list[Fraction]]:
        rows = []
        for _ in range(n):
            w = [rng.randint(0, 5) for _ in range(n)]
            if sum(w) == 0:
                w[rng.randrange(n)] = 1
            rows.append([Fraction(x, sum(w)) for x in w])
        return rows

    def test_iterated_dobrushin_random_property(self) -> None:
        rng = random.Random(20261206)
        for _ in range(60):
            n = rng.randint(2, 4)
            k = rng.randint(1, 5)
            mats = [self._random_stochastic(rng, n) for _ in range(k)]
            vals = [[Fraction(rng.randint(-6, 6)) for _ in range(2)] for _ in range(n)]
            diam, bound = iterated_collapse_certificate_exact(mats, vals)
            self.assertLessEqual(diam, bound)
            # same value through the product matrix A_{k-1}...A_0
            prod_vals = apply_attention_exact(matrix_product_exact(mats), vals)
            self.assertEqual(token_diameter_exact(prod_vals), diam)

    def test_iterated_dobrushin_tight_and_slack(self) -> None:
        a = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(0), Fraction(1)]]
        self.assertEqual(dobrushin_overlap_exact(a), Fraction(1, 2))
        diam, bound = iterated_collapse_certificate_exact([a], [[0], [1]])
        self.assertEqual((diam, bound), (Fraction(1, 2), Fraction(1, 2)))  # equality
        diam2, bound2 = iterated_collapse_certificate_exact([a, a, a], [[0], [1]])
        self.assertEqual(diam2, Fraction(1, 8))
        self.assertEqual(bound2, Fraction(1, 8))
        # both zero when the initial diameter is zero
        diam3, bound3 = iterated_collapse_certificate_exact([a], [[1], [1]])
        self.assertEqual((diam3, bound3), (Fraction(0), Fraction(0)))
        # strictly slack: rows 0,1 have disjoint support (coefficient 1), values collapse anyway
        b = [[1, 0, 0], [0, 1, 0], [Fraction(1, 2), Fraction(1, 2), 0]]
        diam4, bound4 = iterated_collapse_certificate_exact([b], [[0], [0], [1]])
        self.assertEqual((diam4, bound4), (Fraction(0), Fraction(1)))
        # identity attention never contracts; uniform attention collapses in one step
        ident = [[1, 0], [0, 1]]
        self.assertEqual(iterated_collapse_certificate_exact([ident] * 4, [[0], [3]]), (3, 3))
        uni = [[Fraction(1, 2)] * 2] * 2
        self.assertEqual(iterated_collapse_certificate_exact([uni, ident], [[0], [3]]), (0, 0))

    def test_rank_wall_bruteforce_small(self) -> None:
        # Brute force: all 2x2 matrices with entries in {-1,-1/2,0,1/2,1} of rank <= 1.
        grid = [Fraction(x, 2) for x in range(-2, 3)]
        best = None
        for entries in itertools.product(grid, repeat=4):
            m = [list(entries[:2]), list(entries[2:])]
            if matrix_rank_exact(m) <= 1:
                r = identity_residual_exact(m)
                best = r if best is None else min(best, r)
        self.assertEqual(best, Fraction(1))  # = N - d, attained (e.g. diag(1, 0))
        # 3x3, rank <= 1 and <= 2 on a coarser grid: floor N - d never violated, attained
        grid3 = [Fraction(0), Fraction(1)]
        mins = {1: None, 2: None}
        for entries in itertools.product(grid3, repeat=9):
            m = [list(entries[0:3]), list(entries[3:6]), list(entries[6:9])]
            rk = matrix_rank_exact(m)
            for d in (1, 2):
                if rk <= d:
                    r = identity_residual_exact(m)
                    mins[d] = r if mins[d] is None else min(mins[d], r)
        self.assertEqual(mins[1], Fraction(2))
        self.assertEqual(mins[2], Fraction(1))

    def test_rank_wall_feature_maps(self) -> None:
        rng = random.Random(7)
        for _ in range(40):
            n, d = 4, rng.randint(1, 3)
            pq = [[Fraction(rng.randint(-3, 3), 2) for _ in range(d)] for _ in range(n)]
            pk = [[Fraction(rng.randint(-3, 3), 2) for _ in range(d)] for _ in range(n)]
            m = [
                [sum((pq[i][c] * pk[j][c] for c in range(d)), Fraction(0)) for j in range(n)]
                for i in range(n)
            ]
            self.assertLessEqual(matrix_rank_exact(m), d)
            self.assertGreaterEqual(identity_residual_exact(m), n - d)

    def test_new_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            dobrushin_overlap_exact([[Fraction(1, 2), Fraction(1, 4)], [1, 0]])
        with self.assertRaises(ValueError):
            apply_attention_exact([[1]], [[1], [2]])
        with self.assertRaises(ValueError):
            token_diameter_exact([])
        with self.assertRaises(ValueError):
            matrix_product_exact([])
        with self.assertRaises(ValueError):
            matrix_rank_exact([])


if __name__ == "__main__":
    unittest.main()
