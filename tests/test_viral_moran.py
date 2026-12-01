"""Tests for antiviral R0 clearance, SIR peak invariant, Michaelis-Menten AUC, and Moran fixation."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.viral_moran import (
    antiviral_critical_efficacy,
    dual_inhibitor_efficacy,
    michaelis_menten_auc,
    mm_superproportional_excess,
    moran_fixation_probability,
    sir_peak_infected,
)


class ViralMoranTests(unittest.TestCase):
    def test_antiviral_r0_clearance_and_dual_synergy(self) -> None:
        r0 = Fraction(5)
        eps_crit = antiviral_critical_efficacy(r0)
        self.assertEqual(eps_crit, Fraction(4, 5))
        self.assertLess((1 - Fraction(41, 50)) * r0, 1)
        self.assertGreater((1 - Fraction(39, 50)) * r0, 1)

        comb = dual_inhibitor_efficacy(Fraction(3, 5), Fraction(3, 5))
        self.assertEqual(comb, Fraction(21, 25))
        self.assertGreater(comb, eps_crit)
        self.assertLess((1 - comb) * r0, 1)

    def test_sir_peak_infected_exact(self) -> None:
        t0, i0, r0 = 100.0, 1.0, 4.0
        peak = sir_peak_infected(t0, i0, r0)
        t_star = t0 / r0
        # Verify invariant at T* recovers exact peak and every other T > 0 gives strictly smaller I
        invariant = t0 + i0 - t_star * math.log(t0)
        self.assertAlmostEqual(invariant - t_star + t_star * math.log(t_star), peak, places=12)
        for t in (5.0, 15.0, 24.0, 26.0, 50.0, 100.0):
            i_val = invariant - t + t_star * math.log(t)
            self.assertLess(i_val, peak)

    def test_michaelis_menten_superproportional_auc(self) -> None:
        vmax, km, c0, alpha = Fraction(10), Fraction(4), Fraction(6), Fraction(3)
        auc_1 = michaelis_menten_auc(vmax, km, c0)
        auc_a = michaelis_menten_auc(vmax, km, alpha * c0)
        excess = mm_superproportional_excess(vmax, c0, alpha)
        self.assertEqual(auc_a - alpha * auc_1, excess)
        self.assertGreater(excess, 0)

    def test_moran_fixation_exact_recurrence_and_beneficial_limit(self) -> None:
        # Neutral drift r = 1
        for i in range(6):
            self.assertEqual(moran_fixation_probability(Fraction(1), 5, i), Fraction(i, 5))

        # Beneficial mutant r = 3/2, N = 6: verify boundaries and exact interior recurrence
        r = Fraction(3, 2)
        n = 6
        self.assertEqual(moran_fixation_probability(r, n, 0), Fraction(0))
        self.assertEqual(moran_fixation_probability(r, n, n), Fraction(1))
        for i in range(1, n):
            lhs = moran_fixation_probability(r, n, i)
            rhs = (r / (r + 1)) * moran_fixation_probability(r, n, i + 1) + (
                Fraction(1, 1) / (r + 1)
            ) * moran_fixation_probability(r, n, i - 1)
            self.assertEqual(lhs, rhs)

        # Beneficial finite-size advantage > 1 - 1/r and strict monotonicity in N
        limit = 1 - Fraction(1, 1) / r
        prev = moran_fixation_probability(r, 1, 1)
        self.assertGreater(prev, limit)
        for pop in range(2, 12):
            cur = moran_fixation_probability(r, pop, 1)
            self.assertGreater(cur, limit)
            self.assertLess(cur, prev)
            prev = cur

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            antiviral_critical_efficacy(Fraction(0))
        with self.assertRaises(ValueError):
            dual_inhibitor_efficacy(Fraction(1), Fraction(1, 2))
        with self.assertRaises(ValueError):
            sir_peak_infected(0.0, 1.0, 2.0)
        with self.assertRaises(ValueError):
            mm_superproportional_excess(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            moran_fixation_probability(Fraction(0), 5, 1)


if __name__ == "__main__":
    unittest.main()
