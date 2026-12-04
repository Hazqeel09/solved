"""Unit tests for solved.markov_mixing."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.markov_mixing import (
    cheeger_relaxation_sandwich,
    spectral_mixing_time_ceiling,
    tv_and_chi_square,
)


class MarkovMixingTests(unittest.TestCase):
    def test_tv_chi2_mixing_and_cheeger(self) -> None:
        pi = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
        mu = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        two_tv, chi2 = tv_and_chi_square(pi, mu)
        self.assertLessEqual(two_tv * two_tv, chi2)

        t_mix = spectral_mixing_time_ceiling(0.25, 0.04, 0.05)
        self.assertAlmostEqual(math.exp(-t_mix * 0.25) / (2.0 * math.sqrt(0.04)), 0.05, places=14)

        lo, hi = cheeger_relaxation_sandwich(Fraction(1, 4))
        self.assertEqual(lo, Fraction(2, 1))
        self.assertEqual(hi, Fraction(32, 1))
        self.assertLess(lo, hi)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            tv_and_chi_square([Fraction(0), Fraction(1)], [Fraction(1, 2), Fraction(1, 2)])
        with self.assertRaises(ValueError):
            spectral_mixing_time_ceiling(0.0, 0.1, 0.05)
        with self.assertRaises(ValueError):
            cheeger_relaxation_sandwich(Fraction(0))


if __name__ == "__main__":
    unittest.main()
