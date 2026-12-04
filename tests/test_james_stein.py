"""Unit tests for solved.james_stein."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.james_stein import (
    empirical_bayes_shrinkage,
    james_stein_risk,
    pooled_posterior_variance,
    target_encoding_mse,
)


class JamesSteinTests(unittest.TestCase):
    def test_emp_bayes_stein_target_and_pooling(self) -> None:
        a_s, opt_r = empirical_bayes_shrinkage(Fraction(4), Fraction(2))
        self.assertEqual(a_s, Fraction(1, 2))
        self.assertEqual(opt_r, Fraction(2))
        self.assertLess(opt_r, Fraction(4))

        self.assertEqual(james_stein_risk(2, Fraction(1), Fraction(1, 5)), Fraction(2))
        self.assertLess(james_stein_risk(5, Fraction(1), Fraction(1, 5)), Fraction(5))

        mse, m_star, opt_mse = target_encoding_mse(
            Fraction(4), Fraction(6), Fraction(2), Fraction(1)
        )
        self.assertEqual(m_star, Fraction(3))
        self.assertLess(opt_mse, mse)
        self.assertLess(opt_mse, Fraction(6, 4))

        vp = pooled_posterior_variance(Fraction(4), Fraction(6), Fraction(3))
        self.assertEqual(vp, Fraction(4, 3))
        self.assertLess(vp, Fraction(4))
        self.assertLess(vp, Fraction(2))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            empirical_bayes_shrinkage(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            james_stein_risk(0, Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            target_encoding_mse(Fraction(0), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            pooled_posterior_variance(Fraction(0), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
