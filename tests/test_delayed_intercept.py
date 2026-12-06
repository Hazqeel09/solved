"""Tests for the blind-window pursuit value and the elementary delayed-intercept lemmas.

Independent oracle: exact simulation (Fractions) of the discrete game in which both agents use
piecewise-constant accelerations on a grid, solved by brute-force min-max / max-min enumeration.
"""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction as F

from solved.delayed_intercept import (
    actuator_lag_deficit,
    ballistic_coast_range_threshold,
    blind_capture_guaranteed,
    blind_pursuit_value,
    evader_first_value,
    exact_norm,
    free_flight,
    latency_squared_miss_floor,
    max_feasible_delay,
    pursuit_closure_time,
    reach_radius,
)


def simulate_1d(x0: F, v0: F, accels: tuple[F, ...], tau: F) -> F:
    """Exact endpoint of x'' = a_k on cell k (cells of length tau/N), by stepping."""
    h = tau / len(accels)
    x, v = x0, v0
    for a in accels:
        x += v * h + a * h * h / 2
        v += a * h
    return x


def grid_values(x_p, v_p, x_e, v_e, a_p_levels, a_e_levels, tau, n):
    ends_p = sorted(
        {simulate_1d(x_p, v_p, s, tau) for s in itertools.product(a_p_levels, repeat=n)}
    )
    ends_e = sorted(
        {simulate_1d(x_e, v_e, s, tau) for s in itertools.product(a_e_levels, repeat=n)}
    )
    minmax = min(max(abs(p - e) for e in ends_e) for p in ends_p)
    maxmin = max(min(abs(p - e) for p in ends_p) for e in ends_e)
    return minmax, maxmin


class BlindPursuitValueTests(unittest.TestCase):
    def test_grid_oracle_matches_value_1d(self) -> None:
        tau, a_p, a_e = F(1), F(2), F(1)
        p_levels = [F(k) for k in (-2, -1, 0, 1, 2)]
        e_levels = [F(-1), F(0), F(1)]
        r_p, r_e = reach_radius(a_p, tau), reach_radius(a_e, tau)
        self.assertEqual((r_p, r_e), (1, F(1, 2)))
        for k in range(-40, 41, 3):
            d = F(k, 18)  # c_E - c_P, reachable offsets are multiples of 1/18
            for v_p, v_e in ((F(0), F(0)), (F(1, 3), F(-2, 5))):
                x_p = F(0)
                x_e = x_p + tau * v_p + d - tau * v_e
                minmax, maxmin = grid_values(x_p, v_p, x_e, v_e, p_levels, e_levels, tau, 3)
                cp, ce = (free_flight((x_p,), (v_p,), tau), free_flight((x_e,), (v_e,), tau))
                self.assertEqual(minmax, blind_pursuit_value(cp, ce, a_p, a_e, tau), (k, v_p))
                self.assertEqual(maxmin, evader_first_value(cp, ce, a_p, a_e, tau), (k, v_p))

    def test_no_pure_saddle_when_pursuer_dominates(self) -> None:
        tau, a_p, a_e = F(1), F(2), F(1)
        cp, ce = (F(0),), (F(1, 4),)
        v = blind_pursuit_value(cp, ce, a_p, a_e, tau)
        w = evader_first_value(cp, ce, a_p, a_e, tau)
        self.assertEqual(v, F(1, 2))
        self.assertEqual(w, 0)
        self.assertLess(w, v)

    def test_saddle_when_far(self) -> None:
        tau, a_p, a_e = F(1), F(2), F(1)
        cp, ce = (F(0),), (F(10),)
        self.assertEqual(
            blind_pursuit_value(cp, ce, a_p, a_e, tau), evader_first_value(cp, ce, a_p, a_e, tau)
        )

    def test_grid_value_never_below_exact_value_random(self) -> None:
        rng = random.Random(20261206)
        tau = F(1)
        for _ in range(12):
            a_p, a_e = F(rng.randint(1, 4)), F(rng.randint(1, 3))
            levels_p = [a_p * F(j, 2) for j in range(-2, 3)]
            levels_e = [a_e * F(j) for j in (-1, 0, 1)]
            d = F(rng.randint(-60, 60), 12)
            minmax, _ = grid_values(F(0), F(0), d, F(0), levels_p, levels_e, tau, 2)
            v = blind_pursuit_value((F(0),), (d,), a_p, a_e, tau)
            self.assertGreaterEqual(minmax, v)

    def test_2d_pythagorean_constant_controls(self) -> None:
        tau, a_p, a_e = F(1), F(2), F(1)
        dirs = [(F(1), F(0)), (F(-1), F(0)), (F(0), F(1)), (F(0), F(-1))]
        dirs += [
            (F(sx * a, 5), F(sy * b, 5))
            for sx in (1, -1)
            for sy in (1, -1)
            for a, b in ((3, 4), (4, 3))
        ]
        scales = (F(0), F(1, 2), F(1))

        def ends(c, a_max):
            out = {c}
            for dx, dy in dirs:
                for s in scales:
                    u = (s * a_max * dx, s * a_max * dy)
                    out.add((c[0] + tau**2 / 2 * u[0], c[1] + tau**2 / 2 * u[1]))
            return out

        for dist in (F(0), F(1, 2), F(1), F(5, 2), F(5)):
            c_p = (F(0), F(0))
            c_e = (dist * F(3, 5), dist * F(4, 5))
            ep, ee = ends(c_p, a_p), ends(c_e, a_e)
            dd = lambda p, e: exact_norm((p[0] - e[0], p[1] - e[1]))  # noqa: E731
            # distances between grid points may be irrational: compare squares instead
            sq = lambda p, e: (p[0] - e[0]) ** 2 + (p[1] - e[1]) ** 2  # noqa: E731
            minmax_sq = min(max(sq(p, e) for e in ee) for p in ep)
            v = blind_pursuit_value(c_p, c_e, a_p, a_e, tau)
            self.assertEqual(minmax_sq, v * v, dist)
            self.assertEqual(dd(c_p, c_e), dist)

    def test_capture_condition_matches_value_random(self) -> None:
        rng = random.Random(7)
        for _ in range(300):
            a_p, a_e = F(rng.randint(0, 5)), F(rng.randint(0, 5))
            tau = F(rng.randint(0, 4), 2)
            d = F(rng.randint(-40, 40), 4)
            r = F(rng.randint(0, 40), 8)
            cp, ce = (F(0),), (d,)
            v = blind_pursuit_value(cp, ce, a_p, a_e, tau)
            self.assertEqual(blind_capture_guaranteed(cp, ce, a_p, a_e, tau, r), v <= r)

    def test_zero_delay_and_zero_authority_edges(self) -> None:
        cp, ce = (F(0), F(0)), (F(3), F(4))
        self.assertEqual(blind_pursuit_value(cp, ce, F(5), F(5), F(0)), 5)
        self.assertEqual(blind_pursuit_value(cp, cp, F(0), F(0), F(7)), 0)
        self.assertEqual(blind_pursuit_value(cp, ce, F(0), F(2), F(1)), 6)
        self.assertEqual(evader_first_value(cp, ce, F(0), F(2), F(1)), 6)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            exact_norm((F(1), F(1)))  # sqrt(2) is irrational
        with self.assertRaises(ValueError):
            reach_radius(F(-1), F(1))
        with self.assertRaises(ValueError):
            free_flight((F(0),), (F(0), F(0)), F(1))
        with self.assertRaises(ValueError):
            blind_pursuit_value((F(0),), (F(0), F(0)), F(1), F(1), F(1))


class ElementaryLemmaTests(unittest.TestCase):
    def test_two_point_floor(self) -> None:
        self.assertEqual(latency_squared_miss_floor(F(10), F(2, 100)), F(2, 1000))
        with self.assertRaises(ValueError):
            latency_squared_miss_floor(F(-1), F(1))

    def test_actuator_lag_deficit_bounds(self) -> None:
        # float sanity check, not a certificate
        ap, tau_a, t = 25.0, 0.015, 0.05
        deficit = actuator_lag_deficit(ap, tau_a, t)
        self.assertGreater(deficit, 0.0)
        self.assertLess(deficit, ap * tau_a * t)

    def test_zem_ceiling_and_gap_closure(self) -> None:
        # Float re-evaluation of the closed forms: a sanity check, not an independent oracle.
        tau_max = max_feasible_delay(r_cap=0.025, noise_margin=0.005, a_evader=10.0)
        self.assertAlmostEqual(0.5 * 10.0 * tau_max**2 + 0.005, 0.025, places=12)
        t_star = pursuit_closure_time(d0=1.0, a_pursuer=30.0, a_evader=10.0)
        self.assertAlmostEqual(1.0 + 0.5 * (10.0 - 30.0) * t_star**2, 0.0, places=12)

    def test_ballistic_coast_threshold(self) -> None:
        # Float re-evaluation of the closed form: a sanity check, not an independent oracle.
        d0 = ballistic_coast_range_threshold(v_close=3.0, wake_deflection=0.02, a_evader=10.0)
        self.assertAlmostEqual(0.5 * 10.0 * (d0 / 3.0) ** 2, 0.02, places=12)
        self.assertTrue(math.isfinite(d0))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            pursuit_closure_time(1.0, 10.0, 10.0)
        with self.assertRaises(ValueError):
            max_feasible_delay(0.02, 0.02, 10.0)
        with self.assertRaises(ValueError):
            actuator_lag_deficit(10.0, 0.0, 0.1)


if __name__ == "__main__":
    unittest.main()
