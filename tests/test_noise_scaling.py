"""Unit tests for solved.noise_scaling."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.noise_scaling import (
    chinchilla_symmetric_floor,
    mallows_cp,
    noise_overfit_delta,
    ridge_effective_df,
)


class NoiseScalingTests(unittest.TestCase):
    def test_ridge_mallows_chinchilla_and_overfit(self) -> None:
        s = [Fraction(3), Fraction(1), Fraction(0)]
        df1 = ridge_effective_df(s, Fraction(1))
        df2 = ridge_effective_df(s, Fraction(4))
        self.assertGreater(df1, df2)
        self.assertLessEqual(df1, Fraction(len(s)))

        self.assertEqual(
            mallows_cp(Fraction(100), Fraction(5), Fraction(2), Fraction(0)), Fraction(5)
        )
        self.assertEqual(
            mallows_cp(Fraction(100), Fraction(5), Fraction(2), Fraction(6)), Fraction(8)
        )

        a_c, b_c, c_bud, alpha = 2.0, 8.0, 600.0, 0.5
        floor = chinchilla_symmetric_floor(a_c, b_c, c_bud, alpha)
        for n_tok in (5.0, 25.0, 50.0):
            p_par = c_bud / (6.0 * n_tok)
            loss = a_c * (n_tok ** (-alpha)) + b_c * (p_par ** (-alpha))
            self.assertGreaterEqual(loss, floor - 1e-12)
        # Optimal point where A N^-a = B P^-a => (N/P)^a = A/B = 1/4 => N/P = 1/16, NP = 100 => N=2.5, P=40
        opt_loss = a_c * (2.5 ** (-alpha)) + b_c * (40.0 ** (-alpha))
        self.assertAlmostEqual(opt_loss, floor, places=12)

        self.assertEqual(
            noise_overfit_delta(Fraction(50), Fraction(4), Fraction(3), Fraction(8)),
            Fraction(2, 5),
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ridge_effective_df([Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            mallows_cp(Fraction(10), Fraction(2), Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            chinchilla_symmetric_floor(0.0, 1.0, 10.0, 0.5)
        with self.assertRaises(ValueError):
            noise_overfit_delta(Fraction(10), Fraction(1), Fraction(5), Fraction(5))


if __name__ == "__main__":
    unittest.main()
