"""Tests for perch-and-ambush energy reduction, Erlang-B blocking, and Peclet flux bounds."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.perch_queue import (
    alternating_zero_downtime_rate,
    erlang_b_blocking,
    peclet_flux_gain,
    perch_power_ratio,
    sortie_capacity,
)


class PerchQueueTests(unittest.TestCase):
    def test_perch_power_reduction_and_sortie_capacity(self) -> None:
        # 0.5% active duty cycle with zero standby -> 200x power reduction
        self.assertEqual(
            perch_power_ratio(Fraction(1, 200), Fraction(20), Fraction(0)), Fraction(1, 200)
        )
        ratio = perch_power_ratio(Fraction(1, 100), Fraction(20), Fraction(1, 5))
        self.assertLess(ratio, Fraction(1))

        cap = sortie_capacity(
            battery_energy=Fraction(3600),
            reserve_frac=Fraction(1, 5),
            p_fly=Fraction(12),
            sortie_time=Fraction(4),
        )
        self.assertEqual(cap, Fraction(60))

    def test_erlang_b_quadratic_collapse_and_alternating_rate(self) -> None:
        for a in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 2), Fraction(2)):
            b1 = erlang_b_blocking(1, a)
            b2 = erlang_b_blocking(2, a)
            self.assertGreater(b2, 0)
            self.assertLess(b2, b1)
            self.assertLess(b1, 1)
            self.assertLessEqual(b2, (a / 2) * b1)

        # Zero-downtime rate equals P_chg / E_s when E = N * E_s
        e_s = Fraction(48)
        n = Fraction(50)
        p_chg = Fraction(4)
        self.assertEqual(alternating_zero_downtime_rate(n * e_s, n, p_chg), p_chg / e_s)

    def test_peclet_flux_sandwich(self) -> None:
        for pe in (0.01, 0.2, 1.0, 3.0, 10.0):
            g = peclet_flux_gain(pe)
            self.assertGreater(g, 1.0)
            self.assertGreater(g, pe)
            self.assertLess(g, 1.0 + pe)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            erlang_b_blocking(3, Fraction(1, 2))
        with self.assertRaises(ValueError):
            peclet_flux_gain(0.0)
        with self.assertRaises(ValueError):
            perch_power_ratio(Fraction(1, 2), Fraction(10), Fraction(10))


if __name__ == "__main__":
    unittest.main()
