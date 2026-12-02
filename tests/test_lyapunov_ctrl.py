"""Tests for discrete Lyapunov contraction, ISS tubes, LQR Riccati, saturation, and deadzone."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.lyapunov_ctrl import (
    deadzone_step,
    iss_tube_and_bound,
    lqr_bellman_step,
    lyapunov_geometric_envelope,
    saturation_escape_radius_and_bound,
)


class LyapunovCtrlTests(unittest.TestCase):
    def test_lyapunov_decay_and_iss_tube(self) -> None:
        v0 = Fraction(10)
        alpha = Fraction(1, 5)
        for k in range(6):
            geom = lyapunov_geometric_envelope(v0, alpha, k)
            exp_bound = math.exp(-float(alpha) * k) * float(v0)
            self.assertLessEqual(float(geom), exp_bound + 1e-12)

        radius, b0 = iss_tube_and_bound(Fraction(20), Fraction(1, 2), Fraction(3), Fraction(1), 0)
        self.assertEqual(radius, Fraction(6))
        self.assertEqual(b0, Fraction(20))
        _, b3 = iss_tube_and_bound(Fraction(20), Fraction(1, 2), Fraction(3), Fraction(1), 3)
        self.assertEqual(b3, Fraction(6) + Fraction(14, 8))
        # Positive invariance when V(0) <= R
        _, b_inv = iss_tube_and_bound(Fraction(5), Fraction(1, 2), Fraction(3), Fraction(1), 4)
        self.assertLessEqual(b_inv, radius)

    def test_lqr_bellman_optimality_and_saturation_escape(self) -> None:
        a, b, q, r, p = Fraction(2), Fraction(1), Fraction(1), Fraction(2), Fraction(3)
        x = Fraction(4)
        k_star, p_next, cost_opt, excess_opt = lqr_bellman_step(a, b, q, r, p, x, Fraction(0))
        self.assertEqual(cost_opt, p_next * x * x + excess_opt)
        _, _, cost_star, excess_star = lqr_bellman_step(a, b, q, r, p, x, -k_star * x)
        self.assertEqual(excess_star, Fraction(0))
        self.assertEqual(cost_star, p_next * x * x)
        self.assertLess(cost_star, cost_opt)

        radius, lb3 = saturation_escape_radius_and_bound(
            Fraction(3, 2), Fraction(1), Fraction(3), 3
        )
        self.assertEqual(radius, Fraction(2))
        self.assertEqual(lb3, Fraction(2) + Fraction(27, 8))

    def test_deadzone_chatter_threshold_and_validation(self) -> None:
        # At boundary x = eps: stays inside iff eta <= 2 * eps
        x1, ok1 = deadzone_step(Fraction(1), Fraction(1), Fraction(2))
        self.assertEqual(x1, Fraction(-1))
        self.assertTrue(ok1)
        x2, ok2 = deadzone_step(Fraction(1), Fraction(1), Fraction(5, 2))
        self.assertEqual(x2, Fraction(-3, 2))
        self.assertFalse(ok2)

        with self.assertRaises(ValueError):
            lyapunov_geometric_envelope(Fraction(1), Fraction(1), 2)
        with self.assertRaises(ValueError):
            iss_tube_and_bound(Fraction(1), Fraction(1), Fraction(1), Fraction(1), 1)
        with self.assertRaises(ValueError):
            lqr_bellman_step(
                Fraction(1),
                Fraction(1),
                Fraction(1),
                Fraction(0),
                Fraction(1),
                Fraction(1),
                Fraction(0),
            )
        with self.assertRaises(ValueError):
            saturation_escape_radius_and_bound(Fraction(2), Fraction(1), Fraction(1), 2)
        with self.assertRaises(ValueError):
            deadzone_step(Fraction(0), Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
