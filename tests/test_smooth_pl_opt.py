"""Unit tests for solved.smooth_pl_opt."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.smooth_pl_opt import (
    condition_iterations_required,
    nesterov_vs_gd_rates,
    pl_contraction_envelope,
    smooth_descent_factor,
)


class SmoothPLOptTests(unittest.TestCase):
    def test_smooth_pl_nesterov_and_iters(self) -> None:
        lip = Fraction(4)
        f_opt, opt = smooth_descent_factor(lip, Fraction(1, 4))
        self.assertEqual(f_opt, opt)
        f_sub, _ = smooth_descent_factor(lip, Fraction(1, 8))
        self.assertLess(f_sub, opt)

        geom, exp_c = pl_contraction_envelope(0.5, 4.0, 10)
        self.assertLessEqual(geom, exp_c)

        for kappa in (1.5, 4.0, 100.0):
            r_n, r_g = nesterov_vs_gd_rates(kappa)
            self.assertGreater(r_n, 0.0)
            self.assertLess(r_n, r_g)
            self.assertLess(r_g, 1.0)

        self.assertGreater(condition_iterations_required(10.0, 1e-3), 69.0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            smooth_descent_factor(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            pl_contraction_envelope(5.0, 4.0, 3)
        with self.assertRaises(ValueError):
            nesterov_vs_gd_rates(1.0)
        with self.assertRaises(ValueError):
            condition_iterations_required(10.0, 1.0)


if __name__ == "__main__":
    unittest.main()
