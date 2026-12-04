"""Unit tests for solved.loop_entropy."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.loop_entropy import (
    cyclization_ddg,
    gibbs_helmholtz_stability,
    jacobson_stockmayer_entropy,
    linear_tm_shift,
    max_stability_temperature,
)


class LoopEntropyTests(unittest.TestCase):
    def test_loop_entropy_gibbs_helmholtz_and_tm(self) -> None:
        r_gas = 8.314462618e-3
        s1 = jacobson_stockmayer_entropy(r_gas, 5.0)
        s2 = jacobson_stockmayer_entropy(r_gas, 20.0)
        self.assertLess(s2, s1)
        self.assertAlmostEqual(s1 - s2, 1.5 * r_gas * math.log(4.0), places=14)

        ddg1 = cyclization_ddg(r_gas, 300.0, 10.0)
        ddg2 = cyclization_ddg(r_gas, 310.0, 10.0)
        ddg3 = cyclization_ddg(r_gas, 300.0, 25.0)
        self.assertGreater(ddg1, 0.0)
        self.assertLess(ddg1, ddg2)
        self.assertLess(ddg1, ddg3)

        dhm, tm, dcp = 250.0, 340.0, 6.0
        ts = max_stability_temperature(dhm, tm, dcp)
        g_ts = gibbs_helmholtz_stability(dhm, tm, dcp, ts)
        for t_probe in (240.0, 270.0, ts - 5.0, ts + 5.0, 340.0, 360.0):
            self.assertLess(gibbs_helmholtz_stability(dhm, tm, dcp, t_probe), g_ts)
        self.assertAlmostEqual(gibbs_helmholtz_stability(dhm, tm, dcp, tm), 0.0, places=12)

        shift = linear_tm_shift(Fraction(12, 1), Fraction(3, 4))
        self.assertEqual(shift, Fraction(16, 1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            jacobson_stockmayer_entropy(0.0, 5.0)
        with self.assertRaises(ValueError):
            cyclization_ddg(1.0, 300.0, 1.0)
        with self.assertRaises(ValueError):
            gibbs_helmholtz_stability(100.0, 330.0, 0.0, 300.0)
        with self.assertRaises(ValueError):
            max_stability_temperature(100.0, 0.0, 5.0)
        with self.assertRaises(ValueError):
            linear_tm_shift(Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
