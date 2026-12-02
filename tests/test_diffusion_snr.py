"""Tests for diffusion log-SNR schedules, Tweedie score, Gaussian I-MMSE, and discretization."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.diffusion_snr import (
    gaussian_capacity_nats,
    gaussian_wiener_mmse,
    logistic_alpha,
    schedule_quadratic_error,
    tweedie_mixture_score,
    vp_log_snr,
    vp_snr,
)


class DiffusionSNRTests(unittest.TestCase):
    def test_vp_log_snr_monotonicity_and_logistic_inverse(self) -> None:
        s1 = vp_snr(Fraction(1, 4))
        s2 = vp_snr(Fraction(3, 4))
        self.assertEqual(s1, Fraction(1, 3))
        self.assertEqual(s2, Fraction(3))
        self.assertLess(s1, s2)
        for alpha in (0.05, 0.25, 0.5, 0.85, 0.99):
            lam = vp_log_snr(alpha)
            self.assertAlmostEqual(logistic_alpha(lam), alpha, places=12)
        for lam in (-5.0, -1.0, 0.0, 2.5, 6.0):
            self.assertAlmostEqual(vp_log_snr(logistic_alpha(lam)), lam, places=12)

    def test_tweedie_score_and_immse_numerical_derivative(self) -> None:
        weights = [0.3, 0.5, 0.2]
        means = [-2.0, 0.5, 3.0]
        sigma = 0.8
        x = 0.4
        eps = 1e-6
        p0, _, score = tweedie_mixture_score(weights, means, sigma, x)
        p_plus, _, _ = tweedie_mixture_score(weights, means, sigma, x + eps)
        p_minus, _, _ = tweedie_mixture_score(weights, means, sigma, x - eps)
        fd_score = (p_plus - p_minus) / (2.0 * eps * p0)
        self.assertAlmostEqual(score, fd_score, places=8)

        # Gaussian Wiener MMSE and I-MMSE derivative identity
        v = Fraction(3, 2)
        snr1, snr2 = Fraction(2), Fraction(5)
        m1 = gaussian_wiener_mmse(v, snr1)
        m2 = gaussian_wiener_mmse(v, snr2)
        self.assertGreater(m1, 0)
        self.assertLess(m1, v)
        self.assertLess(m1, Fraction(1) / snr1)
        self.assertLess(m2, m1)
        c_plus = gaussian_capacity_nats(1.5, 2.0 + eps)
        c_minus = gaussian_capacity_nats(1.5, 2.0 - eps)
        self.assertAlmostEqual((c_plus - c_minus) / (2.0 * eps), 0.5 * float(m1), places=8)

    def test_schedule_discretization_and_validation(self) -> None:
        deltas = [Fraction(1, 2), Fraction(3, 2), Fraction(1), Fraction(3)]
        sq_sum, floor, excess = schedule_quadratic_error(deltas)
        self.assertEqual(sq_sum, floor + excess)
        self.assertGreater(excess, 0)
        sq_u, floor_u, excess_u = schedule_quadratic_error([Fraction(3, 2)] * 4)
        self.assertEqual(excess_u, 0)
        self.assertEqual(sq_u, floor_u)

        with self.assertRaises(ValueError):
            vp_snr(Fraction(0))
        with self.assertRaises(ValueError):
            vp_log_snr(1.0)
        with self.assertRaises(ValueError):
            tweedie_mixture_score([], [], 1.0, 0.0)
        with self.assertRaises(ValueError):
            gaussian_wiener_mmse(Fraction(-1), Fraction(1))
        with self.assertRaises(ValueError):
            schedule_quadratic_error([])


if __name__ == "__main__":
    unittest.main()
