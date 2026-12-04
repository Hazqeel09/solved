"""Unit tests for solved.sparse_nsp."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.sparse_nsp import (
    check_nsp_ratio,
    l1_l2_ratio_check,
    robust_nsp_error_ceiling,
)


class SparseNSPTests(unittest.TestCase):
    def test_nsp_robust_stability_and_l1_l2(self) -> None:
        # Perturbation h satisfies strict NSP on S = {0} since |1| < |2| + |1|
        h = [Fraction(1), Fraction(-2), Fraction(1)]
        rho = check_nsp_ratio(h, [0])
        self.assertEqual(rho, Fraction(1, 3))
        self.assertLess(rho, Fraction(1, 1))

        # Verify strict l1 recovery on S-supported x = [5, 0, 0]
        x = [Fraction(5), Fraction(0), Fraction(0)]
        self.assertLess(sum(abs(v) for v in x), sum(abs(xi + hi) for xi, hi in zip(x, h)))

        ceil = robust_nsp_error_ceiling(Fraction(1, 3), Fraction(1, 2))
        self.assertEqual(ceil, Fraction(2, 1))

        l1, bound = l1_l2_ratio_check([3.0, -4.0, 0.0, 1.0])
        self.assertLessEqual(l1, bound + 1e-12)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            check_nsp_ratio([], [])
        with self.assertRaises(ValueError):
            check_nsp_ratio([Fraction(1), Fraction(0)], [0])
        with self.assertRaises(ValueError):
            robust_nsp_error_ceiling(Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            l1_l2_ratio_check([])


if __name__ == "__main__":
    unittest.main()
