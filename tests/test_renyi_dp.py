"""Unit tests for solved.renyi_dp."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.renyi_dp import (
    gaussian_rdp,
    min_noise_variance_for_rdp,
    optimal_rdp_to_dp,
)


class RenyiDPTests(unittest.TestCase):
    def test_gaussian_rdp_conversion_and_var_floor(self) -> None:
        d1 = gaussian_rdp(Fraction(4), Fraction(1), Fraction(2))
        d2 = gaussian_rdp(Fraction(4), Fraction(1), Fraction(4))
        self.assertEqual(d1, Fraction(1, 2))
        self.assertLess(d2, d1)

        b_coeff, delta = 0.2, 1e-5
        a_star, eps_star = optimal_rdp_to_dp(b_coeff, delta)
        self.assertGreater(a_star, 1.0)
        log_d = math.log(1.0 / delta)
        for alpha in (1.5, 3.0, a_star, 20.0):
            val = alpha * b_coeff + log_d / (alpha - 1.0)
            self.assertGreaterEqual(val, eps_star - 1e-12)

        v_min = min_noise_variance_for_rdp(Fraction(10), Fraction(4), Fraction(1), Fraction(2))
        self.assertEqual(v_min, Fraction(10))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            gaussian_rdp(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            optimal_rdp_to_dp(0.0, 1e-5)
        with self.assertRaises(ValueError):
            min_noise_variance_for_rdp(Fraction(1), Fraction(1), Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
