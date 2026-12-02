"""Tests for Kalman gain optimality, steady-state DARE, information fusion, and NIS identity."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.kalman_fusion import (
    information_form_fusion,
    kalman_posterior_variance,
    nis_update_identity,
    optimal_kalman_gain_and_var,
    scalar_dare_steady_state,
)


class KalmanFusionTests(unittest.TestCase):
    def test_kalman_gain_global_optimality(self) -> None:
        p, r = Fraction(3), Fraction(2)
        k_star, v_star = optimal_kalman_gain_and_var(p, r)
        self.assertEqual(k_star, Fraction(3, 5))
        self.assertEqual(v_star, Fraction(6, 5))
        self.assertLess(v_star, min(p, r))
        for k in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(4, 5)):
            v_k = kalman_posterior_variance(p, r, k)
            self.assertEqual(v_k, v_star + (p + r) * (k - k_star) ** 2)
            self.assertGreaterEqual(v_k, v_star)

    def test_dare_fixed_point_and_information_fusion(self) -> None:
        q, r = 0.25, 4.0
        p_star, p_plus = scalar_dare_steady_state(q, r)
        self.assertGreater(p_star, q)
        self.assertAlmostEqual(p_star, (p_star * r) / (p_star + r) + q, places=12)
        self.assertGreater(p_plus, 0.0)
        self.assertLess(p_plus, r)

        p0 = Fraction(5)
        sensors = [Fraction(2), Fraction(3), Fraction(4)]
        p_fused = information_form_fusion(p0, sensors)
        self.assertLess(p_fused, p0)
        for rv in sensors:
            self.assertLess(p_fused, rv)

    def test_nis_identity_and_validation(self) -> None:
        p, r, nu = Fraction(3), Fraction(5), Fraction(7, 2)
        dx_sq, nis = nis_update_identity(p, r, nu)
        self.assertEqual(dx_sq, (p * p / (p + r)) * nis)
        with self.assertRaises(ValueError):
            optimal_kalman_gain_and_var(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            scalar_dare_steady_state(0.0, 1.0)


if __name__ == "__main__":
    unittest.main()
