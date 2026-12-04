"""Unit tests for solved.lll_lattice."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.lll_lattice import (
    gauss_2d_hermite_bound,
    lll_svp_approx_sq,
    lovasz_lower_factor,
    lovasz_swap_ratio,
)


class LLLLatticeTests(unittest.TestCase):
    def test_lovasz_svp_gauss_and_swap(self) -> None:
        self.assertEqual(lovasz_lower_factor(Fraction(3, 4)), Fraction(1, 2))
        self.assertEqual(lll_svp_approx_sq(Fraction(3, 4), 5), Fraction(16, 1))

        # Hexagonal 2D lattice achieves exact Hermite sharpness n1^2 = 1, n2^2 = 3/4
        n1_sq, bound = gauss_2d_hermite_bound(1.0, 0.75)
        self.assertAlmostEqual(n1_sq, bound, places=14)
        n1_sq2, bound2 = gauss_2d_hermite_bound(1.0, 2.0)
        self.assertLess(n1_sq2, bound2)

        ratio = lovasz_swap_ratio(Fraction(4, 1), Fraction(2, 1))
        self.assertEqual(ratio, Fraction(1, 2))
        self.assertLess(ratio, Fraction(3, 4))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            lovasz_lower_factor(Fraction(1, 4))
        with self.assertRaises(ValueError):
            lll_svp_approx_sq(Fraction(3, 4), 0)
        with self.assertRaises(ValueError):
            gauss_2d_hermite_bound(-1.0, 1.0)
        with self.assertRaises(ValueError):
            lovasz_swap_ratio(Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
