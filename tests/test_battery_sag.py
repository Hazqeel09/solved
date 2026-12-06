"""Unit tests for solved.battery_sag."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.battery_sag import (
    constant_current_drain,
    load_power_and_efficiency,
    load_resistance_power,
    max_power_point,
    mission_energy,
    peukert_drain,
    peukert_effective_capacity,
    sag_thrust_fraction,
)


class BatterySagTests(unittest.TestCase):
    def test_max_power_sag_peukert_and_mission(self) -> None:
        voc, r_int = Fraction(42, 10), Fraction(1, 10)
        i_star, p_max, eta_star = max_power_point(voc, r_int)
        self.assertEqual(eta_star, Fraction(1, 2))
        p_off, eta_off = load_power_and_efficiency(voc, r_int, Fraction(10, 1))
        self.assertLess(p_off, p_max)
        self.assertGreater(eta_off, eta_star)
        self.assertEqual(p_max - p_off, r_int * (Fraction(10, 1) - i_star) ** 2)

        rem, loss = sag_thrust_fraction(Fraction(1, 4))
        self.assertEqual(rem, Fraction(9, 16))
        self.assertEqual(loss, Fraction(7, 16))
        self.assertGreater(loss, Fraction(1, 4))

        # Floating-point sanity check only (non-certificate).
        c_ref = peukert_effective_capacity(300.0, 1.0, 1.0, 1.15)
        c_hi = peukert_effective_capacity(300.0, 1.0, 10.0, 1.15)
        self.assertAlmostEqual(c_ref, 300.0, places=12)
        self.assertLess(c_hi, c_ref)

        e1 = mission_energy(Fraction(5), Fraction(15), Fraction(60), Fraction(10))
        e2 = mission_energy(Fraction(5), Fraction(15), Fraction(60), Fraction(20))
        self.assertLess(e1, e2)
        self.assertEqual(e1, Fraction(400))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            max_power_point(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            load_power_and_efficiency(Fraction(4), Fraction(1), Fraction(4))
        with self.assertRaises(ValueError):
            sag_thrust_fraction(Fraction(1))
        with self.assertRaises(ValueError):
            peukert_effective_capacity(300.0, 1.0, 5.0, 1.0)
        with self.assertRaises(ValueError):
            mission_energy(Fraction(10), Fraction(5), Fraction(10), Fraction(2))


class MaxPowerAndPeukertTests(unittest.TestCase):
    def test_max_power_load_brute_force(self) -> None:
        voc, rint = Fraction(12), Fraction(3, 2)
        grid = [Fraction(k, 20) for k in range(1, 400)]
        best = max(grid, key=lambda r: load_resistance_power(voc, rint, r))
        self.assertEqual(best, rint)
        pmax = voc * voc / (4 * rint)
        self.assertEqual(load_resistance_power(voc, rint, rint), pmax)
        for r in grid:
            if r != rint:
                self.assertLess(load_resistance_power(voc, rint, r), pmax)

    def test_efficiency_half_at_max_power(self) -> None:
        rint = Fraction(7, 5)
        self.assertEqual(rint / (rint + rint), Fraction(1, 2))
        effs = [r / (r + rint) for r in (Fraction(k, 10) for k in range(1, 100))]
        self.assertEqual(effs, sorted(effs))

    def test_constant_current_minimizes_peukert_drain_brute_force(self) -> None:
        # Two slots, durations 1 and 2, charge Q fixed; scan all currents on a grid.
        taus = [Fraction(1), Fraction(2)]
        q = Fraction(6)
        for k in (2, 3, 4):
            best = None
            for num in range(0, 6 * 12 + 1):
                i1 = Fraction(num, 12)
                i2 = (q - taus[0] * i1) / taus[1]
                if i2 < 0:
                    continue
                d = peukert_drain(taus, [i1, i2], k)
                best = d if best is None else min(best, d)
                self.assertGreaterEqual(d, constant_current_drain(taus, [i1, i2], k))
            self.assertEqual(best, constant_current_drain(taus, [Fraction(2), Fraction(2)], k))

    def test_equality_only_for_constant_current(self) -> None:
        taus = [Fraction(1), Fraction(1), Fraction(3)]
        self.assertEqual(
            peukert_drain(taus, [Fraction(2)] * 3, 3),
            constant_current_drain(taus, [Fraction(2)] * 3, 3),
        )
        self.assertGreater(
            peukert_drain(taus, [Fraction(1), Fraction(3), Fraction(2)], 3),
            constant_current_drain(taus, [Fraction(1), Fraction(3), Fraction(2)], 3),
        )

    def test_random_property_fixed_seed(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            n = rng.randint(1, 6)
            taus = [Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(n)]
            cur = [Fraction(rng.randint(0, 20), rng.randint(1, 5)) for _ in range(n)]
            k = rng.randint(2, 5)
            lhs = constant_current_drain(taus, cur, k)
            rhs = peukert_drain(taus, cur, k)
            self.assertLessEqual(lhs, rhs)
            self.assertEqual(lhs == rhs, len(set(cur)) == 1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            load_resistance_power(Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            peukert_drain([Fraction(1)], [Fraction(1)], 1)
        with self.assertRaises(ValueError):
            peukert_drain([Fraction(0)], [Fraction(1)], 2)
        with self.assertRaises(ValueError):
            peukert_drain([Fraction(1)], [Fraction(-1)], 2)
        with self.assertRaises(ValueError):
            peukert_drain([Fraction(1)], [], 2)


if __name__ == "__main__":
    unittest.main()
