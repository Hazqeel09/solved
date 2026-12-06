"""Tests for the scalar Kalman filter results, with independent exact oracles."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.kalman_fusion import (
    information_form_fusion,
    kalman_posterior_variance,
    nis,
    nis_update_identity,
    optimal_kalman_gain_and_var,
    riccati_iterate,
    riccati_step,
    scalar_dare_bounds,
    scalar_dare_steady_state,
    sequential_fusion,
)


def joseph_variance_from_joint_law(a: F, b: F, k: F) -> F:
    """Independent oracle: exact variance of the error (1-K) e - K n after the update
    x_hat + K (z - x_hat), where e = +-a and n = +-b are independent fair signs (so Var e = a^2,
    Var n = b^2), by enumerating the four equally likely outcomes."""
    outcomes = [((1 - k) * se * a - k * sn * b) for se in (1, -1) for sn in (1, -1)]
    return sum(o * o for o in outcomes) / 4


class JosephTests(unittest.TestCase):
    def test_posterior_variance_decomposition_and_uniqueness(self) -> None:
        rng = random.Random(5)
        for _ in range(60):
            a, b = (
                F(rng.randint(1, 20), rng.randint(1, 5)),
                F(rng.randint(1, 20), rng.randint(1, 5)),
            )
            p, r = a * a, b * b
            ks, vs = optimal_kalman_gain_and_var(p, r)
            self.assertEqual(ks, p / (p + r))
            self.assertEqual(1 / vs, 1 / p + 1 / r)  # precision identity
            self.assertLess(vs, min(p, r))
            k = F(rng.randint(-20, 30), 10)
            v = kalman_posterior_variance(p, r, k)
            self.assertEqual(v, vs + (p + r) * (k - ks) ** 2)
            self.assertEqual(v, joseph_variance_from_joint_law(a, b, k))
            if k != ks:
                self.assertGreater(v, vs)  # unique minimiser

    def test_gain_extremes(self) -> None:
        p, r = F(3), F(2)
        self.assertEqual(kalman_posterior_variance(p, r, F(0)), p)  # ignore measurement
        self.assertEqual(kalman_posterior_variance(p, r, F(1)), r)  # trust measurement
        for bad in ((F(0), F(1)), (F(1), F(-1))):
            with self.assertRaises(ValueError):
                optimal_kalman_gain_and_var(*bad)
            with self.assertRaises(ValueError):
                kalman_posterior_variance(*bad, F(1, 2))


class DareTests(unittest.TestCase):
    def test_closed_form_exact_case(self) -> None:
        # Q = 2, R = 3/2: sqrt(4 + 12) = 4, P* = 3
        lo, hi = scalar_dare_bounds(F(2), F(3, 2), 5)
        self.assertLessEqual(lo, 3)
        self.assertGreaterEqual(hi, 3)
        self.assertEqual(riccati_step(F(3), F(2), F(3, 2)), 3)

    def test_riccati_iteration_converges_to_bracket_from_any_start(self) -> None:
        rng = random.Random(9)
        for _ in range(25):
            q, r = (
                F(rng.randint(1, 12), rng.randint(1, 4)),
                F(rng.randint(1, 12), rng.randint(1, 4)),
            )
            lo, hi = scalar_dare_bounds(q, r, 12)
            self.assertLessEqual(hi - lo, F(1, 10**12))
            c = r * r / ((q + r) ** 2)
            self.assertLess(c, 1)
            for p0 in (F(0), F(1, 100), F(5), F(10**4)):
                first = riccati_step(p0, q, r)
                # proven bound: |f^{n+1}(P0) - P*| <= c^n |f(P0) - P*|
                for n in (0, 1, 5, 20):
                    x = riccati_iterate(p0, q, r, n + 1)
                    self.assertLessEqual(
                        abs(x - hi) - F(1, 10**12), c**n * (abs(first - hi) + F(1, 10**12))
                    )
            x = riccati_iterate(F(7), q, r, 400)
            self.assertTrue(lo - F(1, 10**6) <= x <= hi + F(1, 10**6))
            # P* bounds: Q < P* ; P* - Q < R
            self.assertGreater(lo, q - F(1, 10**12))
            self.assertLess(hi - q, r + F(1, 10**12))

    def test_unique_positive_fixed_point_by_scan(self) -> None:
        # f(P) = P on a rational grid has at most the solution near P*; other root is negative
        q, r = F(2), F(3, 2)
        grid = [F(k, 8) for k in range(1, 400)]
        fixed = [p for p in grid if riccati_step(p, q, r) == p]
        self.assertEqual(fixed, [F(3)])
        # residual sign change exactly at P*: f(P) > P below, f(P) < P above
        self.assertTrue(all(riccati_step(p, q, r) > p for p in grid if p < 3))
        self.assertTrue(all(riccati_step(p, q, r) < p for p in grid if p > 3))

    def test_stabilising_closed_loop(self) -> None:
        _q, r = F(2), F(3, 2)
        p = F(3)
        k = p / (p + r)
        self.assertEqual(1 - k, r / (p + r))
        self.assertTrue(0 < 1 - k < 1)

    def test_float_helper_and_validation(self) -> None:
        p, post = scalar_dare_steady_state(2.0, 1.5)
        self.assertAlmostEqual(p, 3.0)  # sanity only (float)
        self.assertAlmostEqual(post, 1.0)
        for bad in ((0, 1), (1, 0), (-1, 1)):
            with self.assertRaises(ValueError):
                scalar_dare_steady_state(*bad)
            with self.assertRaises(ValueError):
                scalar_dare_bounds(F(bad[0]), F(bad[1]))
        with self.assertRaises(ValueError):
            riccati_step(F(-1), F(1), F(1))
        with self.assertRaises(ValueError):
            riccati_iterate(F(1), F(1), F(1), -1)
        self.assertEqual(riccati_iterate(F(4), F(1), F(1), 0), 4)


class FusionTests(unittest.TestCase):
    def test_sequential_equals_information_form_any_order(self) -> None:
        rng = random.Random(17)
        for _ in range(30):
            p0 = F(rng.randint(1, 15), rng.randint(1, 4))
            rs = [F(rng.randint(1, 15), rng.randint(1, 4)) for _ in range(rng.randint(0, 5))]
            target = information_form_fusion(p0, rs)
            self.assertEqual(sequential_fusion(p0, rs), target)
            shuffled = rs[:]
            rng.shuffle(shuffled)
            self.assertEqual(sequential_fusion(p0, shuffled), target)
            self.assertLessEqual(target, p0)
            for r in rs:
                self.assertLess(target, r)
            if rs:
                self.assertLess(target, p0)

    def test_fusion_validation_and_no_sensor(self) -> None:
        self.assertEqual(information_form_fusion(F(5), []), 5)
        with self.assertRaises(ValueError):
            information_form_fusion(F(0), [F(1)])
        with self.assertRaises(ValueError):
            sequential_fusion(F(1), [F(0)])

    def test_open_loop_delay_inflation(self) -> None:
        q, post = F(1, 3), F(2)
        self.assertEqual(riccati_iterate_open(post, q, 5) - riccati_iterate_open(post, q, 2), 3 * q)


def riccati_iterate_open(p: F, q: F, d: int) -> F:
    """Open-loop prediction over d unmeasured steps, by repeated addition of Q."""
    for _ in range(d):
        p += q
    return p


class NisTests(unittest.TestCase):
    def test_update_identity_and_monotonicity(self) -> None:
        rng = random.Random(23)
        for _ in range(40):
            p, r = F(rng.randint(1, 9), rng.randint(1, 3)), F(rng.randint(1, 9), rng.randint(1, 3))
            nu = F(rng.randint(-9, 9), rng.randint(1, 3))
            dx2, n = nis_update_identity(p, r, nu)
            self.assertEqual(dx2, (p * p / (p + r)) * n)
            self.assertGreaterEqual(n, 0)
            r2 = r + F(rng.randint(1, 5), 3)
            if nu != 0:
                self.assertLess(nis(p, r2, nu), nis(p, r, nu))
            else:
                self.assertEqual(nis(p, r2, nu), nis(p, r, nu))  # zero innovation: not strict

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            nis(F(0), F(1), F(1))


if __name__ == "__main__":
    unittest.main()
