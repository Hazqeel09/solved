"""Unit tests for solved.noisy_bisect."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.noisy_bisect import (
    bisect_width_after_steps,
    bonferroni_e_threshold,
    eprocess_min_samples,
    log_wealth_gap,
)


class NoisyBisectTests(unittest.TestCase):
    def test_bisect_log_wealth_eprocess_and_bonferroni(self) -> None:
        w = Fraction(16, 1)
        self.assertEqual(bisect_width_after_steps(w, 4), Fraction(1, 1))
        self.assertEqual(
            bisect_width_after_steps(w, 5),
            bisect_width_after_steps(w, 4) / 2,
        )

        for u in (-0.5, -0.25, -0.01, 0.0, 0.25, 1.0, 3.0):
            self.assertGreaterEqual(log_wealth_gap(u), -1e-15)
        self.assertAlmostEqual(log_wealth_gap(0.0), 0.0, places=15)

        n_min = eprocess_min_samples(0.05, 0.1)
        self.assertGreater(n_min, 29.9)
        self.assertLess(n_min, 30.0)

        t1 = bonferroni_e_threshold(Fraction(1, 20), 1)
        t5 = bonferroni_e_threshold(Fraction(1, 20), 5)
        self.assertEqual(t1, Fraction(20, 1))
        self.assertEqual(t5, Fraction(100, 1))
        self.assertGreater(t5, t1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            bisect_width_after_steps(Fraction(0), 2)
        with self.assertRaises(ValueError):
            log_wealth_gap(-0.6)
        with self.assertRaises(ValueError):
            eprocess_min_samples(1.0, 0.1)
        with self.assertRaises(ValueError):
            bonferroni_e_threshold(Fraction(1, 20), 0)


if __name__ == "__main__":
    unittest.main()
