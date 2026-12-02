"""Tests for multi-dose pharmacokinetic compartments, loading doses, and therapeutic windows."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.pk_compartment import (
    clearance_auc_and_cavg,
    half_life_steady_state_fraction,
    max_safe_dosing_interval,
    multidose_steady_state,
)


class PKCompartmentTests(unittest.TestCase):
    def test_multidose_loading_and_therapeutic_window(self) -> None:
        c5, c_ss, c_tr, d_load = multidose_steady_state(100.0, 10.0, 0.1, 8.0, 5)
        self.assertLess(c5, c_ss)
        self.assertAlmostEqual(c_ss / c_tr, math.exp(0.8), places=12)
        self.assertAlmostEqual(d_load / 10.0, c_ss, places=12)
        # Invariance under maintenance dose
        self.assertAlmostEqual(c_ss * math.exp(-0.8) + 100.0 / 10.0, c_ss, places=12)

        tau_max = max_safe_dosing_interval(2.0, 8.0, 0.1)
        self.assertAlmostEqual(tau_max, math.log(4.0) / 0.1, places=12)

    def test_half_life_rule_auc_invariance_and_validation(self) -> None:
        self.assertEqual(half_life_steady_state_fraction(5), Fraction(31, 32))
        auc1, cavg1 = clearance_auc_and_cavg(
            Fraction(100), Fraction(10), Fraction(1, 5), Fraction(4)
        )
        auc2, cavg2 = clearance_auc_and_cavg(
            Fraction(100), Fraction(10), Fraction(1, 5), Fraction(8)
        )
        self.assertEqual(auc1, auc2)  # AUC_tau invariant to dosing interval!
        self.assertEqual(auc1, Fraction(50))
        self.assertEqual(cavg1, Fraction(25, 2))
        self.assertEqual(cavg2, Fraction(25, 4))

        with self.assertRaises(ValueError):
            multidose_steady_state(0.0, 10.0, 0.1, 8.0, 5)
        with self.assertRaises(ValueError):
            max_safe_dosing_interval(5.0, 5.0, 0.1)
        with self.assertRaises(ValueError):
            half_life_steady_state_fraction(-1)
        with self.assertRaises(ValueError):
            clearance_auc_and_cavg(Fraction(100), Fraction(0), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
