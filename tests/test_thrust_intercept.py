"""Tests for rate-limited tilt reach and elementary thrust-vectoring lemmas."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.thrust_intercept import (
    ceiling_escape_feasible,
    coupled_lateral_accel_ceiling,
    required_hover_sprint_twr,
    slew_blind_miss_inflation,
    tilt_blind_miss_floor_linear,
    tilt_hi_displacement_gtan,
    tilt_hi_displacement_linear,
    tilt_lo_displacement_linear,
    tilted_axial_inflow_positive,
)


class ThrustInterceptTests(unittest.TestCase):
    def test_thrust_tilt_pareto_and_hover_sprint_twr(self) -> None:
        # Float re-evaluation of the closed forms: a sanity check, not an independent oracle.
        c0, k0, m0 = coupled_lateral_accel_ceiling(9.81, 25.0, 0.0, math.radians(45.0))
        c1, k1, m1 = coupled_lateral_accel_ceiling(9.81, 25.0, 5.0, math.radians(45.0))
        self.assertGreater(c0, c1)  # higher climb shrinks thrust-circle authority
        self.assertAlmostEqual(k0, 9.81, places=9)
        self.assertAlmostEqual(m0, min(c0, k0), places=12)
        self.assertAlmostEqual(m1, min(c1, k1), places=12)

        twr = required_hover_sprint_twr(10.0, 10.0)
        self.assertAlmostEqual(twr, math.sqrt(2.0), places=12)

    def test_slew_miss_ceiling_suction_and_inflow_cone(self) -> None:
        # Re-evaluation of the closed forms: a sanity check, not an independent oracle.
        t_slew, d_miss = slew_blind_miss_inflation(
            Fraction(1, 2), Fraction(10), Fraction(1, 50), Fraction(20)
        )
        self.assertEqual(t_slew, Fraction(1, 10))
        self.assertEqual(
            d_miss,
            Fraction(20) * Fraction(1, 50) * Fraction(1, 10) + Fraction(10) * Fraction(1, 100),
        )

        # Far from ceiling -> escape positive; flush at ceiling with strong suction -> jammed
        margin_far, ok_far = ceiling_escape_feasible(
            Fraction(2), Fraction(5), Fraction(1), Fraction(1, 2)
        )
        self.assertTrue(ok_far)
        self.assertGreater(margin_far, 0)
        margin_close, ok_close = ceiling_escape_feasible(
            Fraction(2), Fraction(0), Fraction(1), Fraction(1, 2)
        )
        self.assertFalse(ok_close)
        self.assertLess(margin_close, 0)

        v_pos, ok_pos = tilted_axial_inflow_positive(1.0, 1.0, math.radians(30.0))
        self.assertTrue(ok_pos)
        self.assertGreater(v_pos, 0.0)
        v_neg, ok_neg = tilted_axial_inflow_positive(-3.0, 1.0, math.radians(30.0))
        self.assertFalse(ok_neg)
        self.assertLess(v_neg, 0.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            coupled_lateral_accel_ceiling(9.81, 9.0, 0.0, 0.5)
        with self.assertRaises(ValueError):
            slew_blind_miss_inflation(Fraction(0), Fraction(5), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            required_hover_sprint_twr(0.0, 1.0)
        with self.assertRaises(ValueError):
            ceiling_escape_feasible(Fraction(1), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            tilted_axial_inflow_positive(1.0, 1.0, math.pi / 2.0)


def lateral_displacement(thetas: list[Fraction], h: Fraction, tau: Fraction) -> Fraction:
    """Exact integral_0^tau (tau - s) theta(s) ds for piecewise-linear theta with knot values
    `thetas` at spacing h (Simpson is exact on each quadratic piece)."""
    total = Fraction(0)
    for k in range(len(thetas) - 1):
        a, b = k * h, (k + 1) * h
        fa, fb = (tau - a) * thetas[k], (tau - b) * thetas[k + 1]
        fm = (tau - (a + b) / 2) * (thetas[k] + thetas[k + 1]) / 2
        total += h / 6 * (fa + 4 * fm + fb)
    return total


class TiltReachTests(unittest.TestCase):
    def test_enumeration_oracle_matches_extremes(self) -> None:
        # Slopes in {-omega, 0, +omega} over 6 segments; the clip time (c - theta0)/omega lies on
        # the grid, so the extremal histories are among the enumerated ones.
        tau, n = Fraction(3), 6
        h = tau / n
        for omega, c, theta0 in (
            (Fraction(1), Fraction(1, 1), Fraction(0)),
            (Fraction(1, 2), Fraction(1, 2), Fraction(-1, 4)),
            (Fraction(2), Fraction(1), Fraction(0)),
            (Fraction(1, 1), Fraction(3, 2), Fraction(3, 2)),
            (Fraction(1, 2), Fraction(2), Fraction(0)),
        ):
            best_hi, best_lo = None, None
            for slopes in itertools.product((-omega, Fraction(0), omega), repeat=n):
                knots = [theta0]
                for s in slopes:
                    knots.append(knots[-1] + s * h)
                if any(abs(t) > c for t in knots):
                    continue
                x = lateral_displacement(knots, h, tau)
                best_hi = x if best_hi is None else max(best_hi, x)
                best_lo = x if best_lo is None else min(best_lo, x)
            hi = tilt_hi_displacement_linear(theta0, omega, c, tau)
            lo = tilt_lo_displacement_linear(theta0, omega, c, tau)
            self.assertEqual(best_hi, hi, (omega, c, theta0))
            self.assertEqual(best_lo, lo, (omega, c, theta0))
            self.assertEqual(tilt_blind_miss_floor_linear(theta0, omega, c, tau), (hi - lo) / 2)

    def test_random_admissible_histories_stay_inside_interval(self) -> None:
        rng = random.Random(1206)
        tau, n = Fraction(2), 8
        h = tau / n
        for _ in range(200):
            omega = Fraction(rng.randint(0, 6), 2)
            c = Fraction(rng.randint(1, 6), 3)
            theta0 = Fraction(rng.randint(-3, 3), 3) * c / 3
            knots = [theta0]
            for _ in range(n):
                step = Fraction(rng.randint(-4, 4), 4) * omega * h
                knots.append(max(-c, min(c, knots[-1] + step)))
            x = lateral_displacement(knots, h, tau)
            self.assertLessEqual(x, tilt_hi_displacement_linear(theta0, omega, c, tau))
            self.assertGreaterEqual(x, tilt_lo_displacement_linear(theta0, omega, c, tau))

    def test_edges(self) -> None:
        tau = Fraction(2)
        # omega = 0: tilt frozen at theta0, displacement theta0 tau^2 / 2 on both sides
        self.assertEqual(
            tilt_hi_displacement_linear(Fraction(1, 2), Fraction(0), Fraction(1), tau), 1
        )
        self.assertEqual(
            tilt_lo_displacement_linear(Fraction(1, 2), Fraction(0), Fraction(1), tau), 1
        )
        # tau = 0
        self.assertEqual(tilt_blind_miss_floor_linear(Fraction(0), Fraction(1), Fraction(1), 0), 0)
        # fast rate recovers the instantaneous-tilt width c tau^2 as omega -> large
        big = tilt_blind_miss_floor_linear(Fraction(0), Fraction(10**6), Fraction(1), tau)
        self.assertLess(big, Fraction(1) * tau**2 / 2)
        self.assertGreater(big, Fraction(1) * tau**2 / 2 - Fraction(1, 10**3))
        # width never exceeds c tau^2 (instantaneous-tilt bound), strictly below for finite omega
        for omega in (Fraction(1, 4), Fraction(1), Fraction(5)):
            w = tilt_blind_miss_floor_linear(Fraction(0), omega, Fraction(1), tau)
            self.assertLess(w, tau**2 / 2)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            tilt_hi_displacement_linear(Fraction(2), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            tilt_hi_displacement_linear(Fraction(0), Fraction(-1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            tilt_hi_displacement_gtan(9.81, 0.0, 1.0, math.pi / 2, 1.0)

    def test_gtan_float_sanity_not_a_certificate(self) -> None:
        # Float sanity check: random admissible tilt histories never exceed the fastest-increase one.
        rng = random.Random(5)
        g, omega, c, tau, theta0 = 9.81, 2.0, 0.6, 1.0, -0.1
        top = tilt_hi_displacement_gtan(g, theta0, omega, c, tau)
        n = 200
        h = tau / n
        for _ in range(30):
            th = theta0
            total = 0.0
            for i in range(n):
                th = max(-c, min(c, th + rng.uniform(-omega, omega) * h))
                total += (tau - (i + 0.5) * h) * g * math.tan(th) * h
            self.assertLessEqual(total, top + 1e-6)


if __name__ == "__main__":
    unittest.main()
