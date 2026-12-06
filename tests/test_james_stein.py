"""Tests for solved.james_stein: exact Gaussian moments and seeded simulations."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from mpmath import cos, exp, gamma, inf, mp, mpf, quad, sin

from solved.james_stein import (
    empirical_bayes_shrinkage,
    gaussian_moment,
    james_stein_estimate,
    poly_derivative,
    poly_expectation,
    pooled_posterior_variance,
    shrinkage_mse,
    simulate_risks,
    squared_error,
    stein_gap,
    target_encoding_mse,
    truncation_gain,
)

F = Fraction


class GaussianMomentTests(unittest.TestCase):
    def test_known_moments(self) -> None:
        self.assertEqual(gaussian_moment(F(0), F(1), 4), 3)
        self.assertEqual(gaussian_moment(F(0), F(2), 4), 12)
        self.assertEqual(gaussian_moment(F(3), F(5), 1), 3)
        self.assertEqual(gaussian_moment(F(3), F(5), 2), 14)  # theta^2 + sig2
        self.assertEqual(gaussian_moment(F(1), F(1), 0), 1)
        self.assertEqual(gaussian_moment(F(2), F(0), 3), 8)  # degenerate variance

    @mp.workdps(30)
    def test_moments_vs_numerical_quadrature(self) -> None:
        theta, sig2 = F(1, 2), F(3, 2)
        for k in range(0, 7):
            num = quad(
                lambda x, k=k: (
                    x**k
                    * exp(-((x - mpf(1) / 2) ** 2) / (2 * mpf(3) / 2))
                    / (2 * mp.pi * mpf(3) / 2) ** 0.5
                ),
                [-inf, inf],
            )
            exact = gaussian_moment(theta, sig2, k)
            self.assertAlmostEqual(float(num), float(exact), places=10)  # non-certificate

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            gaussian_moment(F(0), F(1), -1)
        with self.assertRaises(ValueError):
            gaussian_moment(F(0), F(-1), 2)


class SteinLemmaTests(unittest.TestCase):
    def test_exact_for_random_polynomials(self) -> None:
        rng = random.Random(20)
        for _ in range(100):
            coeffs = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(rng.randint(1, 7))]
            theta = F(rng.randint(-4, 4), rng.randint(1, 3))
            sig2 = F(rng.randint(1, 6), rng.randint(1, 3))
            self.assertEqual(stein_gap(coeffs, theta, sig2), 0)

    def test_fails_without_the_variance_factor(self) -> None:
        # E[(X - theta) g(X)] = sig2 E[g'] and not E[g'] unless sig2 = 1.
        coeffs = [F(0), F(1)]  # g(x) = x, g' = 1
        lhs = poly_expectation([F(0), F(-1), F(1)], F(1), F(3))  # E[(X-1) X] = sig2
        self.assertEqual(lhs, 3)
        self.assertNotEqual(lhs, poly_expectation(poly_derivative(coeffs), F(1), F(3)))

    @mp.workdps(30)
    def test_numerical_quadrature_for_non_polynomial_g(self) -> None:
        # g = sin and g = x exp(-x^2) (non-certificate numerical check of Stein's lemma).
        theta, s2 = mpf(1) / 3, mpf(7) / 4

        def dens(x):
            return exp(-((x - theta) ** 2) / (2 * s2)) / (2 * mp.pi * s2) ** 0.5

        for g, dg in (
            (sin, cos),
            (lambda x: x * exp(-x * x), lambda x: (1 - 2 * x * x) * exp(-x * x)),
        ):
            lhs = quad(lambda x: (x - theta) * g(x) * dens(x), [-inf, inf])
            rhs = s2 * quad(lambda x: dg(x) * dens(x), [-inf, inf])
            self.assertAlmostEqual(float(lhs), float(rhs), places=12)


class ShrinkageTests(unittest.TestCase):
    def test_eb_closed_form_matches_gaussian_expectation(self) -> None:
        # E[((1-a) X + a mu0 - theta)^2] by exact polynomial expectation equals the closed form.
        rng = random.Random(21)
        for _ in range(60):
            theta = F(rng.randint(-5, 5), rng.randint(1, 3))
            mu0 = F(rng.randint(-5, 5), rng.randint(1, 3))
            sig2 = F(rng.randint(1, 6), rng.randint(1, 3))
            a = F(rng.randint(-3, 9), 6)
            # polynomial in x: ((1-a) x + (a mu0 - theta))^2
            b, c = 1 - a, a * mu0 - theta
            exact = poly_expectation([c * c, 2 * b * c, b * b], theta, sig2)
            self.assertEqual(exact, shrinkage_mse(sig2, theta - mu0, a))

    def test_optimal_shrinkage_beats_every_grid_point(self) -> None:
        sig2, d = F(2), F(3)
        a_star, opt = empirical_bayes_shrinkage(sig2, d)
        self.assertEqual(shrinkage_mse(sig2, d, a_star), opt)
        self.assertLess(opt, sig2)  # strictly beats the MLE (alpha = 0)
        for k in range(-20, 41):
            a = F(k, 20)
            self.assertGreaterEqual(shrinkage_mse(sig2, d, a), opt)
            if a != a_star:
                self.assertGreater(shrinkage_mse(sig2, d, a), opt)

    def test_zero_offset_shrinks_to_prior_mean(self) -> None:
        a_star, opt = empirical_bayes_shrinkage(F(2), F(0))
        self.assertEqual((a_star, opt), (1, 0))

    def test_target_encoding_grid(self) -> None:
        n, s2, t2 = F(4), F(3), F(2)
        _, m_star, opt = target_encoding_mse(n, s2, t2, F(1))
        self.assertEqual(target_encoding_mse(n, s2, t2, m_star)[0], opt)
        self.assertLess(opt, s2 / n)
        for k in range(1, 60):
            m = F(k, 8)
            mse = target_encoding_mse(n, s2, t2, m)[0]
            self.assertGreaterEqual(mse, opt)
            self.assertEqual(mse == opt, m == m_star)

    def test_pooling_reduces_variance(self) -> None:
        for vp, s2, n in ((F(1), F(2), F(3)), (F(5), F(1, 3), F(1)), (F(1, 7), F(9), F(100))):
            v = pooled_posterior_variance(vp, s2, n)
            self.assertLess(v, vp)
            self.assertLess(v, s2 / n)
            self.assertGreater(v, 0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            empirical_bayes_shrinkage(F(0), F(1))
        with self.assertRaises(ValueError):
            target_encoding_mse(F(1), F(1), F(1), F(0))
        with self.assertRaises(ValueError):
            pooled_posterior_variance(F(1), F(0), F(1))
        with self.assertRaises(ValueError):
            james_stein_estimate([], F(1))


class JamesSteinTests(unittest.TestCase):
    def test_estimator_exact_values(self) -> None:
        # d = 3, sig2 = 1, x = (1, 2, 2): ||x||^2 = 9, factor 1 - 1/9.
        est = james_stein_estimate([F(1), F(2), F(2)], F(1))
        self.assertEqual(est, [F(8, 9), F(16, 9), F(16, 9)])
        # d = 2: coefficient (d-2) sig2 = 0, so the estimator is the MLE.
        self.assertEqual(james_stein_estimate([F(1), F(5)], F(3)), [F(1), F(5)])
        self.assertEqual(james_stein_estimate([F(0)] * 4, F(1)), [F(0)] * 4)

    def test_truncation_pointwise(self) -> None:
        rng = random.Random(22)
        for _ in range(200):
            d = rng.randint(1, 4)
            y = [F(rng.randint(-5, 5)) for _ in range(d)]
            th = [F(rng.randint(-5, 5)) for _ in range(d)]
            s = -F(rng.randint(1, 20), rng.randint(1, 5))
            inner = sum((a * b for a, b in zip(y, th)), F(0))
            gain = truncation_gain(y, th, s)
            if any(y) and inner >= 0:
                self.assertGreater(gain, 0)
            # without alignment the pointwise claim can fail: a counterexample exists.
        self.assertLess(truncation_gain([F(1)], [F(-1)], F(-1, 2)), 0)

    def test_pointwise_claim_requires_alignment_hypothesis(self) -> None:
        # y = 1, theta = -1: <y, theta> < 0, s = -1 gives s y = theta exactly.
        self.assertEqual(squared_error([F(-1)], [F(-1)]), 0)
        self.assertGreater(squared_error([F(0)], [F(-1)]), 0)

    def test_monte_carlo_identity_at_origin(self) -> None:
        # Non-certificate: at theta = 0 the James-Stein risk is exactly 2 sig2 (E[1/chi2_d] = 1/(d-2)).
        d, sig2 = 6, 1.5
        out = simulate_risks([0.0] * d, sig2, 40000, seed=1)
        self.assertLess(abs(out["js"] - 2 * sig2), 5 * out["js_se"])
        self.assertLess(abs(out["mle"] - d * sig2), 5 * out["mle_se"])
        self.assertLess(out["diff"] + 5 * out["diff_se"], 0)

    def test_monte_carlo_risk_identity_away_from_origin(self) -> None:
        # Non-certificate: E[loss_JS - (d sig2 - (d-2)^2 sig2^2 / ||X||^2)] = 0 (Stein's identity).
        for theta in ([1.0] * 5, [2.0, -1.0, 0.5, 0.0, 3.0, 1.0], [10.0] * 5):
            out = simulate_risks(theta, 1.0, 30000, seed=7)
            self.assertLess(abs(out["resid"]), 5 * out["resid_se"], theta)
            # JS is not worse than the MLE beyond sampling error, even far from the origin.
            self.assertLess(out["diff"], 5 * out["diff_se"], theta)

    @mp.workdps(25)
    def test_expected_inverse_chi_square_by_quadrature(self) -> None:
        # Non-certificate: E[1/chi2_d] = 1/(d-2) for d >= 3 (the value behind risk 2 at theta = 0).
        for d in (3, 4, 7):

            def dens(t, d=d):
                return t ** (mpf(d) / 2 - 1) * exp(-t / 2) / (2 ** (mpf(d) / 2) * gamma(mpf(d) / 2))

            val = quad(lambda t: dens(t) / t, [0, 1, inf])
            self.assertAlmostEqual(float(val), 1 / (d - 2), places=10)

    def test_simulation_validation(self) -> None:
        with self.assertRaises(ValueError):
            simulate_risks([0.0, 0.0], 1.0, 10, 0)  # d = 2: no improvement possible
        with self.assertRaises(ValueError):
            simulate_risks([0.0] * 3, 0.0, 10, 0)


if __name__ == "__main__":
    unittest.main()
