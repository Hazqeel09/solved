"""Tests for diffusion log-SNR schedules, Tweedie score, Wiener risk, and discretization."""

from __future__ import annotations

import itertools
import unittest
from fractions import Fraction

from solved.diffusion_snr import (
    gaussian_capacity_nats,
    gaussian_wiener_mmse,
    linear_risk_by_enumeration,
    logistic_alpha,
    schedule_quadratic_error,
    tweedie_mixture_score,
    vp_log_snr,
    vp_snr,
    wiener_gain,
)


class DiffusionSNRTests(unittest.TestCase):
    def test_vp_log_snr_monotonicity_and_logistic_inverse(self) -> None:
        s1 = vp_snr(Fraction(1, 4))
        s2 = vp_snr(Fraction(3, 4))
        self.assertEqual(s1, Fraction(1, 3))
        self.assertEqual(s2, Fraction(3))
        self.assertLess(s1, s2)
        # float round-trip: sanity check, not a certificate
        for alpha in (0.05, 0.25, 0.5, 0.85, 0.99):
            lam = vp_log_snr(alpha)
            self.assertAlmostEqual(logistic_alpha(lam), alpha, places=12)
        for lam in (-5.0, -1.0, 0.0, 2.5, 6.0):
            self.assertAlmostEqual(vp_log_snr(logistic_alpha(lam)), lam, places=12)

    def test_tweedie_score_and_rate_numerical_derivative(self) -> None:
        # Float finite-difference checks below are sanity checks, not certificates.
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

        # Wiener MMSE and derivative of the Gaussian rate formula (float finite difference: sanity check, not a certificate)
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

    def test_channel_linear_mmse_by_enumeration(self) -> None:
        # Independent oracle: exact 4-outcome enumeration of E (X - cY)^2, Y = gX + N.
        for x0, g in (
            (Fraction(1), Fraction(1)),
            (Fraction(3, 2), Fraction(2)),
            (Fraction(2), Fraction(-1, 3)),
            (Fraction(1), Fraction(0)),
        ):
            v = x0 * x0
            cstar = wiener_gain(v, g)
            best = linear_risk_by_enumeration(x0, g, cstar)
            self.assertEqual(best, gaussian_wiener_mmse(v, g * g))
            for c in (
                Fraction(-2),
                Fraction(0),
                Fraction(1, 3),
                cstar + Fraction(1, 7),
                Fraction(5),
            ):
                risk = linear_risk_by_enumeration(x0, g, c)
                self.assertEqual(risk, (1 - c * g) ** 2 * v + c * c)
                self.assertLessEqual(best, risk)
                # excess is exactly (1 + g^2 v)(c - c*)^2
                self.assertEqual(risk - best, (1 + g * g * v) * (c - cstar) ** 2)
        with self.assertRaises(ValueError):
            wiener_gain(Fraction(0), Fraction(1))

    def test_uniform_log_snr_spacing_is_unique_minimiser(self) -> None:
        # Brute force over integer step vectors with fixed sum: minimum attained only at uniform.
        k, total = 3, 6
        best = None
        argmins = []
        for d in itertools.product(range(-3, 10), repeat=k):
            if sum(d) != total:
                continue
            sq = sum(x * x for x in d)
            if best is None or sq < best:
                best, argmins = sq, [d]
            elif sq == best:
                argmins.append(d)
        self.assertEqual(best, total * total // k)
        self.assertEqual(argmins, [(2, 2, 2)])


if __name__ == "__main__":
    unittest.main()
