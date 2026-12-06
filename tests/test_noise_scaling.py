"""Tests for solved.noise_scaling: risk and RSS by enumeration of the noise law."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.noise_scaling import (
    brute_force_risk_rss,
    chinchilla_loss,
    chinchilla_symmetric_floor,
    enumerate_noise,
    mallows_cp_value,
    noise_overfit_delta,
    ridge_coord_risk,
    ridge_effective_df,
    ridge_h,
    ridge_improves_criterion,
    smoother_risk_formula,
    smoother_rss_formula,
)


def two_point(a: F) -> list[tuple[F, F]]:
    """Mean 0, variance a^2."""
    return [(a, F(1, 2)), (-a, F(1, 2))]


def three_point(a: F) -> list[tuple[F, F]]:
    """Mean-zero law on {a, -a, 0} with probabilities (3/8, 3/8, 1/4); variance 3 a^2 / 4."""
    return [(a, F(3, 8)), (-a, F(3, 8)), (F(0), F(1, 4))]


class SmootherTests(unittest.TestCase):
    def test_risk_rss_cp_by_enumeration(self) -> None:
        rng = random.Random(5)
        for _ in range(30):
            n = rng.randint(1, 4)
            a = F(rng.randint(1, 4), rng.randint(1, 3))
            sig2 = a * a
            outcomes = enumerate_noise([two_point(a) for _ in range(n)])
            h = [F(rng.randint(0, 5), 5) for _ in range(n)]
            mu = [F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
            risk, rss = brute_force_risk_rss(outcomes, h, mu)
            self.assertEqual(risk, smoother_risk_formula(sig2, h, mu))
            self.assertEqual(rss, smoother_rss_formula(sig2, h, mu))
            cp = mallows_cp_value(rss, sig2, sum(h, F(0)), n)
            self.assertEqual(cp, risk)  # C_p is exactly unbiased: both are expectations

    def test_dependent_and_non_gaussian_noise(self) -> None:
        # Noise coordinates fully dependent (eps_2 = eps_1) and a three-point law: only the
        # coordinate means and variances matter.
        a = F(2)
        out = [(w, (v, v)) for v, w in two_point(a)]
        h, mu = [F(1, 3), F(3, 4)], [F(1), F(-2)]
        risk, rss = brute_force_risk_rss(out, h, mu)
        self.assertEqual(risk, smoother_risk_formula(a * a, h, mu))
        self.assertEqual(rss, smoother_rss_formula(a * a, h, mu))
        law = three_point(F(2))
        var3 = sum(w * v * v for v, w in law)
        self.assertEqual(sum(w * v for v, w in law), 0)
        out3 = enumerate_noise([law, law])
        risk3, rss3 = brute_force_risk_rss(out3, h, mu)
        self.assertEqual(risk3, smoother_risk_formula(var3, h, mu))
        self.assertEqual(rss3, smoother_rss_formula(var3, h, mu))

    def test_projection_cp_identity(self) -> None:
        a = F(3, 2)
        sig2 = a * a
        n = 4
        outcomes = enumerate_noise([two_point(a) for _ in range(n)])
        h = [F(1), F(1), F(0), F(0)]
        mu = [F(1), F(2), F(3, 2), F(-1)]
        _, rss = brute_force_risk_rss(outcomes, h, mu)
        q = sum(h, F(0))
        b2 = sum(((1 - x) ** 2 * m * m for x, m in zip(h, mu)), F(0))
        self.assertEqual(rss, (n - q) * sig2 + b2)
        self.assertEqual(rss / sig2 - n + 2 * q, q + b2 / sig2)
        self.assertGreater(b2, 0)
        # unbiased model: B = 0 gives exactly q
        mu0 = [F(1), F(2), F(0), F(0)]
        _, rss0 = brute_force_risk_rss(outcomes, h, mu0)
        self.assertEqual(rss0 / sig2 - n + 2 * q, q)

    def test_ridge_risk_and_monotonicity(self) -> None:
        s = [F(3), F(1), F(0), F(1, 2)]
        theta = [F(1), F(-2), F(5), F(1, 3)]
        a = F(1, 2)
        sig2 = a * a
        outcomes = enumerate_noise([two_point(a) for _ in s])
        lams = [F(1, 10), F(1, 2), F(1), F(4), F(50)]
        prev_var = prev_bias = None
        prev_df = None
        for lam in lams:
            h = [ridge_h(x, lam) for x in s]
            mu = [x * t for x, t in zip(s, theta)]
            risk, _ = brute_force_risk_rss(outcomes, h, mu)
            self.assertEqual(
                risk, sum((ridge_coord_risk(sig2, x, t, lam) for x, t in zip(s, theta)), F(0))
            )
            for x, t in zip(
                s, theta
            ):  # closed form (s^2)^2 sigma^2 + lam^2 (s t)^2 over (s^2+lam)^2
                self.assertEqual(
                    ridge_coord_risk(sig2, x, t, lam),
                    (sig2 * x**4 + lam**2 * (x * t) ** 2) / (x * x + lam) ** 2,
                )
            var = sig2 * sum((x * x for x in h), F(0))
            bias = sum(((1 - x) ** 2 * m * m for x, m in zip(h, mu)), F(0))
            df = ridge_effective_df(s, lam)
            self.assertLessEqual(df, len(s))
            if prev_var is not None:
                self.assertLess(var, prev_var)
                self.assertGreater(bias, prev_bias)
                self.assertLess(df, prev_df)
            prev_var, prev_bias, prev_df = var, bias, df

    def test_hoerl_kennard_criterion_exact(self) -> None:
        rng = random.Random(9)
        wins = losses = 0
        for _ in range(400):
            sig2 = F(rng.randint(1, 6), rng.randint(1, 3))
            s = F(rng.randint(1, 5), rng.randint(1, 3))
            th = F(rng.randint(-6, 6), rng.randint(1, 3))
            lam = F(rng.randint(1, 60), rng.randint(1, 8))
            better = ridge_coord_risk(sig2, s, th, lam) < ridge_coord_risk(sig2, s, th, F(0))
            self.assertEqual(better, ridge_improves_criterion(sig2, s, th, lam))
            wins += better
            losses += not better
            # global sufficient condition lam * th^2 < 2 sig2 implies improvement
            if lam * th * th < 2 * sig2:
                self.assertTrue(better)
        self.assertGreater(wins, 20)
        self.assertGreater(losses, 20)
        # tie case: equality in the criterion gives equal risk
        sig2, s, th = F(1), F(1), F(2)  # s^2 th^2 - sig2 = 3; lam * 3 = 2 -> lam = 2/3
        self.assertEqual(
            ridge_coord_risk(sig2, s, th, F(2, 3)), ridge_coord_risk(sig2, s, th, F(0))
        )

    def test_ridge_h_edges(self) -> None:
        self.assertEqual(ridge_h(F(0), F(0)), 0)
        self.assertEqual(ridge_h(F(2), F(0)), 1)
        self.assertEqual(ridge_h(F(0), F(3)), 0)
        with self.assertRaises(ValueError):
            ridge_h(F(1), F(-1))
        with self.assertRaises(ValueError):
            ridge_effective_df([F(1)], F(0))
        with self.assertRaises(ValueError):
            ridge_improves_criterion(F(1), F(0), F(1), F(1))
        with self.assertRaises(ValueError):
            enumerate_noise([[(F(1), F(1, 2)), (F(-1), F(1, 3))]])
        with self.assertRaises(ValueError):
            mallows_cp_value(F(1), F(0), F(1), 3)


class ScalingTests(unittest.TestCase):
    def test_chinchilla_floor_attained_exactly(self) -> None:
        # alpha = 2, A = 4, B = 1, K = C/6 = 8: T = sqrt(A/B) K = 16, N = sqrt(T) = 4, P = K/N = 2.
        a, b, alpha = F(4), F(1), 2
        loss = chinchilla_loss(a, b, alpha, F(4), F(2))
        self.assertEqual(loss, F(1, 2))
        # float sanity check only (the exact floor is the Fraction 1/2 asserted above)
        self.assertAlmostEqual(
            float(loss), chinchilla_symmetric_floor(4.0, 1.0, 48.0, 2.0), places=12
        )
        # every other split of 6 N P = 48 is at least as large (exact rational enumeration)
        for n in (F(1, 2), F(1), F(2), F(3), F(5), F(8), F(16)):
            p = F(8) / n
            self.assertGreaterEqual(chinchilla_loss(a, b, alpha, n, p), loss)
        self.assertGreater(chinchilla_loss(a, b, alpha, F(2), F(4)), loss)  # strict off optimum
        with self.assertRaises(ValueError):
            chinchilla_symmetric_floor(0.0, 1.0, 10.0, 0.5)
        with self.assertRaises(ValueError):
            chinchilla_loss(F(1), F(1), 0, F(1), F(1))

    def test_noise_overfit_delta(self) -> None:
        self.assertEqual(noise_overfit_delta(F(50), F(4), F(3), F(8)), F(2, 5))
        with self.assertRaises(ValueError):
            noise_overfit_delta(F(10), F(1), F(5), F(5))


if __name__ == "__main__":
    unittest.main()
