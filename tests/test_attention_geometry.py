"""Edge-case and exact-oracle tests for attention geometry barriers."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.attention_geometry import (
    dobrushin_contraction_coeff_exact,
    linear_attention_identity_floor_exact,
    log_sum_exp_sandwich_numeric,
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


if __name__ == "__main__":
    unittest.main()
