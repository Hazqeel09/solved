"""Unit tests for solved.ledoit_wolf."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.ledoit_wolf import (
    ledoit_wolf_optimal,
    marchenko_pastur_cond,
    regularized_lda_snr,
    shrunk_condition_number,
)


class LedoitWolfTests(unittest.TestCase):
    def test_shrinkage_conditioning_mp_and_lda(self) -> None:
        b2, d2 = Fraction(3), Fraction(6)
        a_star, opt_r = ledoit_wolf_optimal(b2, d2)
        self.assertEqual(a_star, Fraction(1, 3))
        self.assertEqual(opt_r, Fraction(2))
        self.assertLess(opt_r, b2)
        self.assertLess(opt_r, d2)

        lmin, lmax, mu = Fraction(1), Fraction(10), Fraction(5)
        k_shrunk = shrunk_condition_number(lmin, lmax, mu, Fraction(1, 4))
        self.assertLess(k_shrunk, lmax / lmin)

        k1 = marchenko_pastur_cond(0.25)
        k2 = marchenko_pastur_cond(0.64)
        self.assertAlmostEqual(k1, 9.0, places=14)
        self.assertGreater(k2, k1)
        self.assertGreater(k1, 1.0 / ((1.0 - math.sqrt(0.25)) ** 2))

        snr0 = regularized_lda_snr(Fraction(4), Fraction(0), Fraction(2))
        snr1 = regularized_lda_snr(Fraction(4), Fraction(3), Fraction(2))
        self.assertEqual(snr0, Fraction(8))
        self.assertLess(snr1, snr0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ledoit_wolf_optimal(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            shrunk_condition_number(Fraction(2), Fraction(1), Fraction(2), Fraction(1, 2))
        with self.assertRaises(ValueError):
            marchenko_pastur_cond(1.0)
        with self.assertRaises(ValueError):
            regularized_lda_snr(Fraction(0), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
