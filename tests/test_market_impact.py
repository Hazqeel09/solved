"""Unit tests for solved.market_impact."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.market_impact import (
    cournot_equilibrium,
    kelly_binary_growth,
    newsvendor_critical_fractile,
    twap_quadratic_cost,
)


class MarketImpactTests(unittest.TestCase):
    def test_newsvendor_cournot_twap_and_kelly(self) -> None:
        f_star = newsvendor_critical_fractile(Fraction(3), Fraction(1))
        self.assertEqual(f_star, Fraction(3, 4))

        q2, _, ratio2 = cournot_equilibrium(Fraction(10), Fraction(1), Fraction(1), 2)
        self.assertEqual(q2, Fraction(3, 1))
        self.assertEqual(ratio2, Fraction(9, 8))

        cost, floor, excess = twap_quadratic_cost([Fraction(1), Fraction(3), Fraction(5)])
        self.assertEqual(cost, floor + excess)
        self.assertGreater(cost, floor)
        c_u, fl_u, ex_u = twap_quadratic_cost([Fraction(3), Fraction(3), Fraction(3)])
        self.assertEqual(ex_u, Fraction(0))
        self.assertEqual(c_u, fl_u)

        f_opt, g_opt = kelly_binary_growth(0.65, 0.30)
        self.assertAlmostEqual(f_opt, 0.30, places=14)
        for f_try in (-0.2, 0.0, 0.15, 0.5, 0.8):
            _, g_try = kelly_binary_growth(0.65, f_try)
            self.assertLess(g_try, g_opt)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            newsvendor_critical_fractile(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            cournot_equilibrium(Fraction(5), Fraction(1), Fraction(5), 2)
        with self.assertRaises(ValueError):
            twap_quadratic_cost([])
        with self.assertRaises(ValueError):
            kelly_binary_growth(0.5, 0.1)


if __name__ == "__main__":
    unittest.main()
