"""Unit tests for solved.msa_covariation."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.msa_covariation import (
    contact_ppv_ratio,
    correlation_sampling_variance,
    effective_depth,
    partial_correlation_three_node,
    schur_precision_2x2,
)


class MSACovariationTests(unittest.TestCase):
    def test_neff_partial_precision_and_ppv(self) -> None:
        sizes = [Fraction(2), Fraction(4), Fraction(4), Fraction(2)]
        neff = effective_depth(sizes)
        self.assertEqual(neff, Fraction(3, 2))
        self.assertLessEqual(Fraction(len(sizes), 4), neff)
        self.assertLessEqual(neff, Fraction(len(sizes), 1))
        self.assertEqual(effective_depth([Fraction(5)] * 10), Fraction(2, 1))

        # Transitive 3-node Markov chain has nonzero marginal r13 but zero partial correlation
        r12, r23 = 0.7, -0.6
        self.assertAlmostEqual(partial_correlation_three_node(r12, r23, r12 * r23), 0.0, places=15)

        r = Fraction(3, 5)
        t11, t12 = schur_precision_2x2(r)
        self.assertEqual(t11 * 1 + t12 * r, Fraction(1, 1))
        self.assertEqual(t11 * r + t12 * 1, Fraction(0, 1))
        self.assertEqual(t12 / t11, -r)
        self.assertGreaterEqual(t11, Fraction(1, 1))

        v1 = correlation_sampling_variance(r, Fraction(10))
        v2 = correlation_sampling_variance(r, Fraction(25))
        self.assertGreater(v1, v2)
        self.assertEqual(v1, Fraction(16, 25) * Fraction(16, 25) / 10)

        ppv_d, ppv_f, ratio = contact_ppv_ratio(Fraction(30), Fraction(10), Fraction(20))
        self.assertLess(ppv_f, ppv_d)
        self.assertEqual(ratio, Fraction(1, 1) + Fraction(20, 40))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            effective_depth([])
        with self.assertRaises(ValueError):
            effective_depth([Fraction(1, 2)])
        with self.assertRaises(ValueError):
            partial_correlation_three_node(1.0, 0.5, 0.5)
        with self.assertRaises(ValueError):
            schur_precision_2x2(Fraction(1, 1))
        with self.assertRaises(ValueError):
            correlation_sampling_variance(Fraction(1, 2), Fraction(0))
        with self.assertRaises(ValueError):
            contact_ppv_ratio(Fraction(10), Fraction(2), Fraction(0))


if __name__ == "__main__":
    unittest.main()
