"""Tests for Cheng-Prusoff IC50 relations and ADME factor arithmetic.

Independent oracles: the IC50 is recovered by exact bisection on the Michaelis-Menten rate law
itself (not from the closed form), and the hepatic extraction ratio from the liver mass balance.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.enzyme_bioavail import (
    competitive_ic50,
    competitive_rate,
    oral_bioavailability,
    uncompetitive_ic50,
    uncompetitive_rate,
    well_stirred_hepatic_extraction,
)

TOL = Fraction(1, 10**12)


def bisect_half_rate(rate, high: Fraction) -> Fraction:
    """Smallest I >= 0 with rate(I) <= rate(0)/2, by exact bisection (rate is decreasing in I)."""
    target = rate(Fraction(0)) / 2
    lo, hi = Fraction(0), high
    assert rate(hi) < target
    for _ in range(80):
        mid = (lo + hi) / 2
        if rate(mid) > target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


class ChengPrusoffTests(unittest.TestCase):
    def test_closed_form_gives_exactly_half_rate(self) -> None:
        vmax, km, ki, s = Fraction(7), Fraction(5), Fraction(3, 2), Fraction(9, 4)
        ic50 = competitive_ic50(ki, s, km)
        self.assertEqual(
            competitive_rate(vmax, km, ki, s, ic50), competitive_rate(vmax, km, ki, s, 0) / 2
        )
        ic50u = uncompetitive_ic50(ki, s, km)
        self.assertEqual(
            uncompetitive_rate(vmax, km, ki, s, ic50u),
            uncompetitive_rate(vmax, km, ki, s, 0) / 2,
        )

    def test_bisection_oracle_matches_formulas(self) -> None:
        rng = random.Random(20261206)
        for _ in range(40):
            vmax = Fraction(rng.randint(1, 20), rng.randint(1, 5))
            km = Fraction(rng.randint(1, 30), rng.randint(1, 6))
            ki = Fraction(rng.randint(1, 30), rng.randint(1, 6))
            s = Fraction(rng.randint(1, 40), rng.randint(1, 6))
            bound = 4 * (ki * (1 + s / km) + ki * (1 + km / s))
            comp = bisect_half_rate(lambda i: competitive_rate(vmax, km, ki, s, i), bound)
            unc = bisect_half_rate(lambda i: uncompetitive_rate(vmax, km, ki, s, i), bound)
            self.assertLess(abs(comp - competitive_ic50(ki, s, km)), TOL * bound)
            self.assertLess(abs(unc - uncompetitive_ic50(ki, s, km)), TOL * bound)

    def test_rate_is_strictly_decreasing_in_inhibitor(self) -> None:
        for rate in (competitive_rate, uncompetitive_rate):
            args = (Fraction(2), Fraction(3), Fraction(1), Fraction(4))
            values = [rate(*args, Fraction(i)) for i in range(6)]
            self.assertEqual(values, sorted(values, reverse=True))
            self.assertEqual(len(set(values)), 6)

    def test_monotonicity_and_crossover(self) -> None:
        ki, km = Fraction(10), Fraction(5)
        subs = [Fraction(k, 4) for k in range(1, 60)]
        comp = [competitive_ic50(ki, s, km) for s in subs]
        unc = [uncompetitive_ic50(ki, s, km) for s in subs]
        self.assertTrue(all(a < b for a, b in zip(comp, comp[1:])))
        self.assertTrue(all(a > b for a, b in zip(unc, unc[1:])))
        self.assertTrue(all(c > ki and u > ki for c, u in zip(comp, unc)))
        for s, c, u in zip(subs, comp, unc):
            self.assertEqual(c < u, s < km)
            self.assertEqual(c > u, s > km)
            self.assertEqual(c == u, s == km)
        self.assertEqual(competitive_ic50(ki, km, km), 2 * ki)
        self.assertEqual(uncompetitive_ic50(ki, km, km), 2 * ki)

    def test_limits(self) -> None:
        # S -> 0: competitive IC50 -> Ki; large S: uncompetitive IC50 -> Ki'
        ki, km = Fraction(2), Fraction(3)
        self.assertLess(competitive_ic50(ki, Fraction(1, 10**9), km) - ki, Fraction(1, 10**8))
        self.assertLess(uncompetitive_ic50(ki, Fraction(10**9), km) - ki, Fraction(1, 10**8))


class HepaticTests(unittest.TestCase):
    def test_extraction_from_mass_balance_oracle(self) -> None:
        rng = random.Random(7)
        for _ in range(50):
            qh = Fraction(rng.randint(1, 50), rng.randint(1, 4))
            fu = Fraction(rng.randint(1, 9), 10)
            cl = Fraction(rng.randint(1, 400), rng.randint(1, 4))
            cin = Fraction(rng.randint(1, 30), rng.randint(1, 3))
            # solve Q (Cin - Cout) = fu CL Cout by exact bisection on [0, Cin]
            lo, hi = Fraction(0), cin
            for _ in range(90):
                mid = (lo + hi) / 2
                if qh * (cin - mid) > fu * cl * mid:
                    lo = mid
                else:
                    hi = mid
            cout = (lo + hi) / 2
            eh, avail = well_stirred_hepatic_extraction(qh, fu, cl)
            self.assertLess(abs((cin - cout) / cin - eh), Fraction(1, 10**15))
            self.assertEqual(eh + avail, 1)
            self.assertTrue(0 < eh < 1)
            self.assertLess(eh, fu * cl / qh)
            self.assertEqual(avail, qh / (qh + fu * cl))

    def test_known_value(self) -> None:
        eh, fh = well_stirred_hepatic_extraction(Fraction(90), Fraction(1, 10), Fraction(300))
        self.assertEqual((eh, fh), (Fraction(1, 4), Fraction(3, 4)))


class BioavailabilityProductTests(unittest.TestCase):
    def test_product_bounds_exhaustive_grid(self) -> None:
        grid = [Fraction(k, 6) for k in range(7)]
        for fa in grid:
            for fg in grid:
                for eh in grid:
                    f = oral_bioavailability(fa, fg, eh)
                    self.assertTrue(0 <= f <= min(fa, fg, 1 - eh))

    def test_bound_attained_and_slack(self) -> None:
        one, zero = Fraction(1), Fraction(0)
        # attained: two factors equal 1 and the third is the minimum
        self.assertEqual(oral_bioavailability(Fraction(1, 3), one, zero), Fraction(1, 3))
        self.assertEqual(oral_bioavailability(one, Fraction(1, 3), zero), Fraction(1, 3))
        self.assertEqual(oral_bioavailability(one, one, Fraction(2, 3)), Fraction(1, 3))
        # slack
        self.assertLess(oral_bioavailability(Fraction(1, 2), Fraction(1, 2), zero), Fraction(1, 2))
        self.assertEqual(oral_bioavailability(zero, one, zero), 0)

    def test_example(self) -> None:
        eh, _ = well_stirred_hepatic_extraction(Fraction(90), Fraction(1, 10), Fraction(300))
        self.assertEqual(oral_bioavailability(Fraction(4, 5), Fraction(1, 2), eh), Fraction(3, 10))


class ValidationTests(unittest.TestCase):
    def test_invalid_inputs(self) -> None:
        one = Fraction(1)
        with self.assertRaises(ValueError):
            competitive_ic50(Fraction(0), one, one)
        with self.assertRaises(ValueError):
            competitive_ic50(one, one, Fraction(-1))
        with self.assertRaises(ValueError):
            uncompetitive_ic50(one, Fraction(0), one)
        with self.assertRaises(ValueError):
            competitive_rate(one, one, one, one, Fraction(-1))
        with self.assertRaises(ValueError):
            uncompetitive_rate(one, one, one, Fraction(0), one)
        with self.assertRaises(ValueError):
            oral_bioavailability(Fraction(2), one, Fraction(0))
        with self.assertRaises(ValueError):
            oral_bioavailability(one, one, Fraction(-1, 10))
        with self.assertRaises(ValueError):
            well_stirred_hepatic_extraction(Fraction(0), one, one)


if __name__ == "__main__":
    unittest.main()
