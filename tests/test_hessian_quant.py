"""Tests for Hessian-weighted quantization, GPTQ Schur compensation, and bit-allocation floors."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.hessian_quant import (
    am_gm_distortion_floor,
    gptq_two_var_compensation,
    group_quant_mse_comparison,
)


class HessianQuantTests(unittest.TestCase):
    def test_gptq_schur_compensation_and_amgm_floor(self) -> None:
        d2, q_min, q_0 = gptq_two_var_compensation(
            Fraction(4), Fraction(2), Fraction(5), Fraction(1)
        )
        self.assertEqual(d2, Fraction(-2, 5))
        self.assertEqual(q_0, Fraction(2))
        self.assertEqual(q_min, Fraction(8, 5))
        self.assertLess(q_min, q_0)

        tot, fl = am_gm_distortion_floor([1.0, 4.0, 16.0])
        self.assertAlmostEqual(fl, 12.0, places=12)
        self.assertGreater(tot, fl)
        tot_eq, fl_eq = am_gm_distortion_floor([4.0, 4.0, 4.0])
        self.assertAlmostEqual(tot_eq, fl_eq, places=12)

    def test_group_quant_drop_and_validation(self) -> None:
        g_mse, glob_mse = group_quant_mse_comparison(
            [Fraction(128), Fraction(128)], [Fraction(1), Fraction(8)], Fraction(7)
        )
        self.assertLess(g_mse, glob_mse)

        with self.assertRaises(ValueError):
            gptq_two_var_compensation(Fraction(1), Fraction(2), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            am_gm_distortion_floor([0.0, 1.0])
        with self.assertRaises(ValueError):
            group_quant_mse_comparison([Fraction(1)], [Fraction(1)], Fraction(0))


if __name__ == "__main__":
    unittest.main()
