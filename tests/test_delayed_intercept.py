"""Tests for delayed-intercept miss floors, actuator lag, ZEM feasibility, and coast cutoff."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.delayed_intercept import (
    actuator_lag_deficit,
    ballistic_coast_range_threshold,
    latency_squared_miss_floor,
    max_feasible_delay,
    pursuit_closure_time,
)


class DelayedInterceptTests(unittest.TestCase):
    def test_latency_squared_miss_floor_exact(self) -> None:
        # 10 m/s^2 evader jink over 20 ms delay -> exact 2.0 mm irreducible floor
        floor = latency_squared_miss_floor(Fraction(10), Fraction(2, 100))
        self.assertEqual(floor, Fraction(2, 1000))

    def test_actuator_lag_deficit_bounds(self) -> None:
        ap, tau_a, t = 25.0, 0.015, 0.05
        deficit = actuator_lag_deficit(ap, tau_a, t)
        self.assertGreater(deficit, 0.0)
        self.assertLess(deficit, ap * tau_a * t)

    def test_zem_feasibility_and_maneuver_ratio(self) -> None:
        tau_max = max_feasible_delay(r_cap=0.025, noise_margin=0.005, a_evader=10.0)
        self.assertAlmostEqual(0.5 * 10.0 * (tau_max**2) + 0.005, 0.025, places=12)

        t_star = pursuit_closure_time(d0=1.0, a_pursuer=30.0, a_evader=10.0)
        self.assertAlmostEqual(1.0 + 0.5 * (10.0 - 30.0) * (t_star**2), 0.0, places=12)

    def test_ballistic_coast_cutoff(self) -> None:
        d0_star = ballistic_coast_range_threshold(v_close=3.0, wake_deflection=0.02, a_evader=10.0)
        self.assertAlmostEqual(0.5 * 10.0 * (d0_star / 3.0) ** 2, 0.02, places=12)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            pursuit_closure_time(1.0, 10.0, 10.0)
        with self.assertRaises(ValueError):
            max_feasible_delay(0.02, 0.02, 10.0)
        with self.assertRaises(ValueError):
            actuator_lag_deficit(10.0, 0.0, 0.1)


if __name__ == "__main__":
    unittest.main()
