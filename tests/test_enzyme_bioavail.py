"""Tests for Cheng-Prusoff inhibition crossover and well-stirred oral bioavailability barriers."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.enzyme_bioavail import (
    competitive_ic50,
    oral_bioavailability,
    uncompetitive_ic50,
    well_stirred_hepatic_extraction,
)


class EnzymeBioavailTests(unittest.TestCase):
    def test_cheng_prusoff_crossover_and_oral_bioavail(self) -> None:
        ki, km = Fraction(10), Fraction(5)
        # S < Km: competitive more potent (lower IC50)
        self.assertLess(
            competitive_ic50(ki, Fraction(2), km), uncompetitive_ic50(ki, Fraction(2), km)
        )
        # S = Km: exact parity = 2 * Ki
        self.assertEqual(competitive_ic50(ki, km, km), Fraction(20))
        self.assertEqual(uncompetitive_ic50(ki, km, km), Fraction(20))
        # S > Km: uncompetitive more potent
        self.assertGreater(
            competitive_ic50(ki, Fraction(10), km), uncompetitive_ic50(ki, Fraction(10), km)
        )

        eh, fh = well_stirred_hepatic_extraction(Fraction(90), Fraction(1, 10), Fraction(300))
        self.assertEqual(eh, Fraction(1, 4))
        self.assertEqual(fh, Fraction(3, 4))
        f_oral = oral_bioavailability(Fraction(4, 5), Fraction(1, 2), eh)
        self.assertEqual(f_oral, Fraction(3, 10))
        self.assertLessEqual(f_oral, min(Fraction(4, 5), Fraction(1, 2), fh))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            competitive_ic50(Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            uncompetitive_ic50(Fraction(1), Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            oral_bioavailability(Fraction(2), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            well_stirred_hepatic_extraction(Fraction(0), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
