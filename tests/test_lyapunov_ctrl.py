"""Tests for discrete Lyapunov decay, ISS tubes, scalar LQR, actuator-saturation escape, deadzone."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.lyapunov_ctrl import (
    deadzone_step,
    iss_tube_and_bound,
    lqr_bellman_step,
    lyapunov_geometric_envelope,
    saturation_escape_radius_and_bound,
    simulate_saturated_unstable,
)
from solved.mpmath_scope import iv_workprec


def _rand_fraction(rng: random.Random, lo: int, hi: int, den: int = 8) -> Fraction:
    return Fraction(rng.randint(lo * den, hi * den), den)


class LyapunovCtrlTests(unittest.TestCase):
    @iv_workprec(80)
    def test_lyapunov_decay_random_sequences_and_exponential_envelope(self) -> None:
        rng = random.Random(1)
        for _ in range(100):
            alpha = Fraction(rng.randint(1, 19), 20)
            v = [Fraction(rng.randint(0, 50), 3)]
            for _k in range(12):  # any V(k+1) in [0, (1-alpha) V(k)] is admissible
                v.append((1 - alpha) * v[-1] * Fraction(rng.randint(0, 10), 10))
            for k, vk in enumerate(v):
                self.assertLessEqual(vk, lyapunov_geometric_envelope(v[0], alpha, k))
        # (1-a)^k <= exp(-a k), rigorous
        for alpha in (Fraction(1, 100), Fraction(1, 5), Fraction(19, 20)):
            for k in (0, 1, 7, 50):
                lhs = (1 - iv.mpf(alpha.numerator) / alpha.denominator) ** k
                rhs = iv.exp(-(iv.mpf(alpha.numerator) / alpha.denominator) * k)
                self.assertLessEqual(lhs.b, rhs.a)
        self.assertEqual(lyapunov_geometric_envelope(Fraction(0), Fraction(1, 2), 5), 0)
        # equality V(k+1) = (1-alpha)V(k) attains the envelope
        self.assertEqual(
            lyapunov_geometric_envelope(Fraction(3), Fraction(1, 4), 3),
            Fraction(3) * Fraction(27, 64),
        )

    def test_iss_tube_random_trajectories_and_invariance(self) -> None:
        rng = random.Random(2)
        for _ in range(100):
            rho = Fraction(rng.randint(0, 9), 10)
            gamma, d = Fraction(rng.randint(0, 6), 2), Fraction(rng.randint(0, 6), 2)
            v0 = Fraction(rng.randint(0, 40), 2)
            radius = gamma * d / (1 - rho)
            v = [v0]
            for _k in range(15):  # any V(k+1) in [0, rho V(k) + gamma d]
                v.append((rho * v[-1] + gamma * d) * Fraction(rng.randint(0, 10), 10))
            for k, vk in enumerate(v):
                self.assertLessEqual(vk, iss_tube_and_bound(v0, rho, gamma, d, k)[1])
                if v0 <= radius:
                    self.assertLessEqual(vk, radius)  # positive invariance of the tube
        # worst case V(k+1) = rho V(k) + gamma d attains the bound exactly
        rho, gamma, d, v0 = Fraction(1, 2), Fraction(3), Fraction(1), Fraction(20)
        v = v0
        for k in range(1, 8):
            v = rho * v + gamma * d
            self.assertEqual(v, iss_tube_and_bound(v0, rho, gamma, d, k)[1])
        # no disturbance: pure geometric decay; rho = 0: immediate collapse to gamma*d
        self.assertEqual(
            iss_tube_and_bound(Fraction(8), Fraction(1, 2), Fraction(0), Fraction(5), 3)[1], 1
        )
        self.assertEqual(
            iss_tube_and_bound(Fraction(8), Fraction(0), Fraction(2), Fraction(3), 1)[1], 6
        )

    def test_lqr_against_parabola_fit_and_grid(self) -> None:
        rng = random.Random(3)
        for _ in range(80):
            a, b = _rand_fraction(rng, -3, 3), _rand_fraction(rng, -3, 3)
            q, p = Fraction(rng.randint(0, 6)), Fraction(rng.randint(0, 6))
            r, x = Fraction(rng.randint(1, 6)), _rand_fraction(rng, -4, 4)

            def cost(u: Fraction) -> Fraction:
                return lqr_bellman_step(a, b, q, r, p, x, u)[2]

            # independent minimiser: exact vertex of the quadratic u -> cost(u) from 3 samples
            c0, c1, cm = cost(Fraction(0)), cost(Fraction(1)), cost(Fraction(-1))
            qa, lin = (c1 + cm) / 2 - c0, (c1 - cm) / 2
            self.assertGreater(qa, 0)  # = r + b^2 p
            u_star, min_cost = -lin / (2 * qa), c0 - lin * lin / (4 * qa)
            k_star, p_next, _, _ = lqr_bellman_step(a, b, q, r, p, x, Fraction(0))
            self.assertEqual(u_star, -k_star * x)
            self.assertEqual(min_cost, p_next * x * x)
            # strict uniqueness on a grid around the minimiser
            for j in range(-5, 6):
                u = u_star + Fraction(j, 4)
                self.assertEqual(cost(u) == min_cost, j == 0)
        # degenerate cases: b = 0 (no control authority) and p = 0 (no terminal cost)
        k, pn, _, _ = lqr_bellman_step(
            Fraction(2),
            Fraction(0),
            Fraction(1),
            Fraction(1),
            Fraction(3),
            Fraction(1),
            Fraction(0),
        )
        self.assertEqual((k, pn), (0, Fraction(1) + Fraction(4) * 3))
        k, pn, _, _ = lqr_bellman_step(
            Fraction(2),
            Fraction(1),
            Fraction(5),
            Fraction(1),
            Fraction(0),
            Fraction(1),
            Fraction(0),
        )
        self.assertEqual((k, pn), (0, 5))

    def test_saturation_escape_random_controls_and_attainment(self) -> None:
        rng = random.Random(4)
        for _ in range(100):
            a = Fraction(rng.randint(9, 30), 8)
            u_max = Fraction(rng.randint(1, 8), 4)
            radius = u_max / (a - 1)
            x0 = (radius + Fraction(rng.randint(1, 12), 4)) * rng.choice((-1, 1))
            controls = [_rand_fraction(rng, -2, 2) % (2 * u_max) - u_max for _ in range(10)]
            xs = simulate_saturated_unstable(a, u_max, x0, controls)
            _, _ = saturation_escape_radius_and_bound(a, u_max, abs(x0), 0)
            for k, xk in enumerate(xs):
                self.assertGreaterEqual(
                    abs(xk), saturation_escape_radius_and_bound(a, u_max, abs(x0), k)[1]
                )
                if k:
                    self.assertGreater(abs(xk), abs(xs[k - 1]))
            # the most helpful admissible control u = -u_max sign(x) attains the bound exactly
            xs_w = [x0]
            for _k in range(10):
                sgn = 1 if xs_w[-1] > 0 else -1
                xs_w.append(a * xs_w[-1] - sgn * u_max)
            for k, xk in enumerate(xs_w):
                self.assertEqual(
                    abs(xk), saturation_escape_radius_and_bound(a, u_max, abs(x0), k)[1]
                )
        # at the threshold |x0| = R the best control holds the state at R: no escape
        a, u_max = Fraction(3, 2), Fraction(1)
        radius = u_max / (a - 1)
        self.assertEqual(simulate_saturated_unstable(a, u_max, radius, [-u_max] * 5)[-1], radius)
        with self.assertRaises(ValueError):
            saturation_escape_radius_and_bound(a, u_max, radius, 3)

    def test_deadzone_threshold_by_exhaustive_grid(self) -> None:
        eps = Fraction(3, 2)
        for j in range(1, 41):
            eta = Fraction(j, 8)
            _, inside = deadzone_step(eps, eps, eta)
            self.assertEqual(inside, eta <= 2 * eps)
            if eta <= eps:  # inward step from every x in [-eps, eps] stays inside
                for i in range(-12, 13):
                    x = eps * Fraction(i, 12)
                    self.assertTrue(deadzone_step(x, eps, eta)[1])
        # eta in (eps, 2 eps]: stays inside from the boundary but some interior point escapes
        eta = Fraction(5, 2)
        self.assertTrue(deadzone_step(eps, eps, eta)[1])
        self.assertFalse(deadzone_step(Fraction(1, 2), eps, eta)[1])
        self.assertEqual(
            deadzone_step(Fraction(0), eps, Fraction(1))[0], Fraction(-1)
        )  # x = 0 steps down

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            lyapunov_geometric_envelope(Fraction(1), Fraction(1), 2)
        with self.assertRaises(ValueError):
            lyapunov_geometric_envelope(Fraction(-1), Fraction(1, 2), 2)
        with self.assertRaises(ValueError):
            iss_tube_and_bound(Fraction(1), Fraction(1), Fraction(1), Fraction(1), 1)
        with self.assertRaises(ValueError):
            lqr_bellman_step(*([Fraction(1)] * 3), Fraction(0), *([Fraction(1)] * 3))
        with self.assertRaises(ValueError):
            saturation_escape_radius_and_bound(Fraction(1), Fraction(1), Fraction(5), 2)
        with self.assertRaises(ValueError):
            simulate_saturated_unstable(Fraction(2), Fraction(1), Fraction(3), [Fraction(2)])
        with self.assertRaises(ValueError):
            deadzone_step(Fraction(0), Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
