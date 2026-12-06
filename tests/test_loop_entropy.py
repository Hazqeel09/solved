"""Tests for solved.loop_entropy.

Independent oracles: the stability curve is recomputed from Kirchhoff's relations
(dH(T) = dHm + dCp (T - Tm), dS(T) = dHm/Tm + dCp ln(T/Tm), dG = dH - T dS) by numerical
integration with mpmath; derivatives and the maximiser are found numerically (central
differences, ternary search); the melting-temperature shift is found by bisection.
The `assertAlmostEqual` checks are float sanity checks, not certificates; the Tm-shift checks
are exact (`Fraction`).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import mpmath

from solved.loop_entropy import (
    cold_denaturation_temperature,
    cyclization_ddg,
    gibbs_helmholtz_stability,
    jacobson_stockmayer_entropy,
    linear_tm_shift,
    max_stability_temperature,
    stability_derivative,
    tm_with_entropic_stabilization,
)

R = 8.314462618e-3


def kirchhoff_dg(dhm: float, tm: float, dcp: float, t: float) -> float:
    """dG(T) = dH(T) - T dS(T) with dH, dS obtained by integrating dCp and dCp/T from Tm."""
    with mpmath.workdps(30):
        dh = dhm + mpmath.quad(lambda x: dcp, [tm, t])
        ds = dhm / tm + mpmath.quad(lambda x: dcp / x, [tm, t])
        return float(dh - t * ds)


class LoopTests(unittest.TestCase):
    def test_entropy_monotone_and_difference(self) -> None:
        s1, s2 = jacobson_stockmayer_entropy(R, 5.0), jacobson_stockmayer_entropy(R, 20.0)
        self.assertLess(s2, s1)
        self.assertAlmostEqual(s1 - s2, 1.5 * R * math.log(4.0), places=14)
        self.assertEqual(jacobson_stockmayer_entropy(R, 1.0), 0.0)

    def test_cost_increases_in_temperature_and_length(self) -> None:
        base = cyclization_ddg(R, 300.0, 10.0)
        self.assertGreater(base, 0.0)
        self.assertLess(base, cyclization_ddg(R, 310.0, 10.0))
        self.assertLess(base, cyclization_ddg(R, 300.0, 25.0))
        self.assertAlmostEqual(base, -300.0 * jacobson_stockmayer_entropy(R, 10.0), places=14)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            jacobson_stockmayer_entropy(0.0, 5.0)
        with self.assertRaises(ValueError):
            jacobson_stockmayer_entropy(1.0, 0.5)
        with self.assertRaises(ValueError):
            cyclization_ddg(1.0, 300.0, 1.0)
        with self.assertRaises(ValueError):
            cyclization_ddg(1.0, -1.0, 2.0)
        with self.assertRaises(ValueError):
            gibbs_helmholtz_stability(100.0, 330.0, -1.0, 300.0)
        with self.assertRaises(ValueError):
            stability_derivative(100.0, 0.0, 5.0, 300.0)
        with self.assertRaises(ValueError):
            max_stability_temperature(100.0, 330.0, 0.0)
        with self.assertRaises(ValueError):
            cold_denaturation_temperature(-1.0, 330.0, 5.0)
        with self.assertRaises(ValueError):
            linear_tm_shift(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            tm_with_entropic_stabilization(Fraction(1), Fraction(300), Fraction(1))


class StabilityCurveTests(unittest.TestCase):
    PARAMS = [(250.0, 340.0, 6.0), (120.0, 330.0, 4.0), (400.0, 350.0, 9.0), (50.0, 310.0, 2.5)]

    def test_matches_kirchhoff_integration(self) -> None:
        for dhm, tm, dcp in self.PARAMS:
            for t in (250.0, 280.0, 300.0, tm, 360.0):
                self.assertAlmostEqual(
                    gibbs_helmholtz_stability(dhm, tm, dcp, t),
                    kirchhoff_dg(dhm, tm, dcp, t),
                    places=7,
                )
            self.assertAlmostEqual(gibbs_helmholtz_stability(dhm, tm, dcp, tm), 0.0, places=12)

    def test_derivative_by_central_difference(self) -> None:
        h = 1e-4
        for dhm, tm, dcp in self.PARAMS:
            for t in (260.0, 300.0, 340.0):
                num = (
                    gibbs_helmholtz_stability(dhm, tm, dcp, t + h)
                    - gibbs_helmholtz_stability(dhm, tm, dcp, t - h)
                ) / (2 * h)
                self.assertAlmostEqual(num, stability_derivative(dhm, tm, dcp, t), places=5)

    def test_maximiser_by_ternary_search(self) -> None:
        for dhm, tm, dcp in self.PARAMS:
            lo, hi = 1.0, 3 * tm
            for _ in range(200):
                m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
                if gibbs_helmholtz_stability(dhm, tm, dcp, m1) < gibbs_helmholtz_stability(
                    dhm, tm, dcp, m2
                ):
                    lo = m1
                else:
                    hi = m2
            ts = max_stability_temperature(dhm, tm, dcp)
            self.assertAlmostEqual((lo + hi) / 2, ts, places=3)
            self.assertAlmostEqual(stability_derivative(dhm, tm, dcp, ts), 0.0, places=12)
            g_ts = gibbs_helmholtz_stability(dhm, tm, dcp, ts)
            rng = random.Random(1)
            for _ in range(50):
                t = rng.uniform(5.0, 2.5 * tm)
                self.assertLessEqual(gibbs_helmholtz_stability(dhm, tm, dcp, t), g_ts + 1e-12)

    def test_cold_denaturation_zero(self) -> None:
        # dHm < dCp * Tm: cold-denaturation zero exists and is below Ts < Tm
        dhm, tm, dcp = 250.0, 340.0, 6.0
        tc = cold_denaturation_temperature(dhm, tm, dcp)
        assert tc is not None
        ts = max_stability_temperature(dhm, tm, dcp)
        self.assertLess(tc, ts)
        self.assertLess(ts, tm)
        self.assertAlmostEqual(gibbs_helmholtz_stability(dhm, tm, dcp, tc), 0.0, places=8)
        self.assertLess(gibbs_helmholtz_stability(dhm, tm, dcp, 0.5 * tc), 0.0)
        self.assertGreater(gibbs_helmholtz_stability(dhm, tm, dcp, 0.5 * (tc + tm)), 0.0)
        self.assertLess(gibbs_helmholtz_stability(dhm, tm, dcp, tm + 1.0), 0.0)
        # dHm >= dCp * Tm: dG(0+) >= 0, no zero below Ts
        self.assertIsNone(cold_denaturation_temperature(500.0, 340.0, 1.0))
        self.assertGreater(gibbs_helmholtz_stability(500.0, 340.0, 1.0, 1e-6), 0.0)

    def test_dcp_zero_is_linear(self) -> None:
        for t in (200.0, 300.0, 400.0):
            self.assertAlmostEqual(
                gibbs_helmholtz_stability(100.0, 300.0, 0.0, t), 100.0 * (1 - t / 300.0), places=12
            )


class TmShiftTests(unittest.TestCase):
    def test_linear_shift_by_bisection(self) -> None:
        dsm, tm, ddg = Fraction(3, 4), Fraction(330), Fraction(12)

        def g(t: Fraction) -> Fraction:  # dG + ddG with dCp = 0 and dHm = dSm Tm
            return dsm * tm * (1 - t / tm) + ddg

        lo, hi = tm, tm + 1000
        for _ in range(100):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if g(mid) > 0 else (lo, mid)
        self.assertLess(abs((lo + hi) / 2 - (tm + linear_tm_shift(ddg, dsm))), Fraction(1, 10**20))
        self.assertEqual(linear_tm_shift(Fraction(12), Fraction(3, 4)), 16)

    def test_entropic_shift(self) -> None:
        dsm, tm = Fraction(3, 4), Fraction(330)
        for c in (Fraction(1, 100), Fraction(1, 4), Fraction(7, 10)):
            root = tm_with_entropic_stabilization(dsm, tm, c)
            self.assertEqual(dsm * (tm - root) + c * root, 0)
            self.assertGreater(root, tm)
        # boundary: c at or above dSm is invalid (no finite root)
        with self.assertRaises(ValueError):
            tm_with_entropic_stabilization(dsm, tm, dsm)


if __name__ == "__main__":
    unittest.main()
