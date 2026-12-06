"""Tests for solved.online_convex using exact rational OGD runs on explicit losses."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.mpmath_scope import iv_workprec
from solved.online_convex import (
    adagrad_telescoping_sum,
    clip_box,
    dot,
    harmonic_number,
    ogd_ceiling,
    ogd_optimal_bound,
    ogd_run,
    regret,
    sqnorm,
    strongly_convex_regret_ceiling,
    vsub,
)

F = Fraction


def quad_problem(rng: random.Random, dim: int, horizon: int, mu: Fraction):
    """Losses f_t(x) = mu/2 ||x - c_t||^2 with rational centers; returns (centers, loss, grad)."""
    centers = [
        tuple(F(rng.randint(-8, 8), rng.randint(1, 4)) for _ in range(dim)) for _ in range(horizon)
    ]

    def loss(t: int, x):
        return mu / 2 * sqnorm(vsub(x, centers[t]))

    def grad(t: int, x):
        return tuple(mu * c for c in vsub(x, centers[t]))

    return centers, loss, grad


def best_in_box(centers, radius: Fraction):
    """Exact minimiser of sum_t ||x - c_t||^2 over the box: clipped mean."""
    k = len(centers[0])
    mean = tuple(sum((c[i] for c in centers), F(0)) / len(centers) for i in range(k))
    return clip_box(mean, radius)


class ConvexRegretTests(unittest.TestCase):
    def test_constant_step_regret_below_ceiling_for_every_comparator(self) -> None:
        rng = random.Random(7)
        for dim, horizon in [(1, 6), (2, 9), (3, 5)]:
            mu = F(1, 2)
            _, loss, grad = quad_problem(rng, dim, horizon, mu)
            radius = F(6)
            x0 = tuple(F(0) for _ in range(dim))
            for eta in (F(1, 20), F(1, 4), F(1, 1)):
                xs, gs = ogd_run(grad, x0, [eta] * horizon, radius)
                # comparator u in the box (the hypothesis hstep needs u in K)
                for _ in range(15):
                    u = tuple(F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(dim))
                    u = clip_box(u, radius)
                    reg = regret(loss, xs, u, horizon)
                    ceil = ogd_ceiling(sqnorm(vsub(x0, u)), eta, [sqnorm(g) for g in gs])
                    self.assertLessEqual(reg, ceil)
                    # projection step contracts toward u (hypothesis of the Lean theorem)
                    for t in range(horizon):
                        z = vsub(xs[t], tuple(eta * c for c in gs[t]))
                        self.assertLessEqual(sqnorm(vsub(xs[t + 1], u)), sqnorm(vsub(z, u)))

    def test_sqrt_t_regret_with_optimal_step(self) -> None:
        # T a perfect square so that eta* = D/(G sqrt T) and the bound D G sqrt T are rational.
        rng = random.Random(11)
        for horizon in (4, 9, 16):
            dim, mu, radius = 2, F(1), F(3)
            centers, loss, grad = quad_problem(rng, dim, horizon, mu)
            x0 = (F(0), F(0))
            u = best_in_box(centers, radius)
            sqrt_t = F(math.isqrt(horizon))
            d_bound = max(F(1), sum(abs(c) for c in vsub(x0, u)))  # L1 norm >= L2 norm >= D
            # a priori gradient bound on the box: |x_i - c_i| <= radius + max|c|, L1 >= L2
            cmax = max(abs(c) for ct in centers for c in ct)
            g_bound = mu * dim * (radius + cmax)
            eta = d_bound / (g_bound * sqrt_t)
            xs, gs = ogd_run(grad, x0, [eta] * horizon, radius)
            for g in gs:
                self.assertLessEqual(sum(abs(c) for c in g), g_bound)
            self.assertLessEqual(regret(loss, xs, u, horizon), d_bound * g_bound * sqrt_t)

    def test_slack_case_constant_loss(self) -> None:
        # same loss every round, comparator = its minimiser: regret is positive but far below
        # the ceiling (the bound is not claimed to be tight here).
        def loss(t: int, x):
            return sqnorm(vsub(x, (F(1),))) / 2

        def grad(t: int, x):
            return vsub(x, (F(1),))

        xs, gs = ogd_run(grad, (F(0),), [F(1, 2)] * 5, None)
        reg = regret(loss, xs, (F(1),), 5)
        self.assertGreater(reg, 0)
        self.assertLess(reg, ogd_ceiling(F(1), F(1, 2), [sqnorm(g) for g in gs]))

    def test_unprojected_run_satisfies_linearized_identity(self) -> None:
        # exact telescoping identity behind ogd_regret_telescope:
        # sum <g_t, x_t-u> = (|x0-u|^2 - |xT-u|^2)/(2 eta) + eta/2 sum |g_t|^2
        rng = random.Random(5)
        _, _, grad = quad_problem(rng, 2, 7, F(2))
        eta = F(1, 3)
        x0, u = (F(1), F(-2)), (F(1, 2), F(3))
        xs, gs = ogd_run(grad, x0, [eta] * 7, None)
        lhs = sum((dot(gs[t], vsub(xs[t], u)) for t in range(7)), F(0))
        rhs = (sqnorm(vsub(x0, u)) - sqnorm(vsub(xs[7], u))) / (2 * eta) + eta / 2 * sum(
            (sqnorm(g) for g in gs), F(0)
        )
        self.assertEqual(lhs, rhs)


class StronglyConvexTests(unittest.TestCase):
    def test_hak_regret_and_log_bound(self) -> None:
        rng = random.Random(23)
        for dim, horizon, mu in [(1, 12, F(1)), (2, 20, F(1, 2)), (3, 8, F(3))]:
            radius = F(5)
            centers, loss, grad = quad_problem(rng, dim, horizon, mu)
            x0 = tuple(F(0) for _ in range(dim))
            etas = [1 / (mu * (t + 1)) for t in range(horizon)]
            xs, gs = ogd_run(grad, x0, etas, radius)
            u = best_in_box(centers, radius)
            reg = regret(loss, xs, u, horizon)
            ceiling = strongly_convex_regret_ceiling([sqnorm(g) for g in gs], mu)
            self.assertLessEqual(reg, ceiling)
            # also for random box comparators
            for _ in range(20):
                v = clip_box(tuple(F(rng.randint(-9, 9), 2) for _ in range(dim)), radius)
                self.assertLessEqual(regret(loss, xs, v, horizon), ceiling)
            g2 = max(sqnorm(g) for g in gs)
            self.assertLessEqual(ceiling, g2 / (2 * mu) * harmonic_number(horizon))
            h = harmonic_number(horizon)
            self.assertLessEqual((iv.mpf(h.numerator) / h.denominator).b, (1 + iv.log(horizon)).a)

    @iv_workprec(80)
    def test_harmonic_log_bound_rigorous(self) -> None:
        self.assertEqual(harmonic_number(1), 1)  # equality case H_1 = 1 + ln 1, exact
        for n in range(2, 60):
            h = harmonic_number(n)
            hv = iv.mpf(h.numerator) / iv.mpf(h.denominator)
            # rigorous: the whole enclosure of H_n lies below that of 1 + ln n, and above ln(n+1)
            self.assertLessEqual(hv.b, (1 + iv.log(n)).a)
            self.assertGreaterEqual(hv.a, iv.log(n + 1).b)
        self.assertEqual(harmonic_number(0), 0)
        self.assertEqual(harmonic_number(4), F(25, 12))

    def test_constant_regret_when_gradients_vanish(self) -> None:
        # losses all minimised at x = 0 and start at 0: gradients 0, regret 0 <= ceiling 0
        def grad(t: int, x):
            return tuple(F(0) for _ in x)

        def loss(t: int, x):
            return F(0)

        xs, gs = ogd_run(grad, (F(0),), [F(1)] * 4, None)
        self.assertEqual(regret(loss, xs, (F(0),), 4), 0)
        self.assertEqual(strongly_convex_regret_ceiling([sqnorm(g) for g in gs], F(1)), 0)


class AdaGradScalarTests(unittest.TestCase):
    @iv_workprec(80)
    def test_scalar_telescoping_with_interval_arithmetic(self) -> None:
        rng = random.Random(99)
        for _ in range(60):
            n = rng.randint(1, 12)
            a = [F(rng.randint(0, 9), rng.randint(1, 4)) for _ in range(n)]
            s0 = F(rng.randint(0, 3), 2)
            s = s0
            lhs = iv.mpf(0)
            ok = True
            for ak in a:
                s += ak
                if s <= 0:
                    ok = False
                    break
                lhs += (
                    iv.mpf(ak.numerator)
                    / ak.denominator
                    / iv.sqrt(iv.mpf(s.numerator) / s.denominator)
                )
            if not ok:
                continue
            rhs = 2 * (
                iv.sqrt(iv.mpf(s.numerator) / s.denominator)
                - iv.sqrt(iv.mpf(s0.numerator) / s0.denominator)
            )
            if all(ak == 0 for ak in a):
                continue  # both sides are exactly 0 (degenerate equality)
            self.assertLessEqual(lhs.b, rhs.a)  # rigorous enclosure comparison

    def test_float_sanity_and_validation(self) -> None:
        eta_s, reg_s = ogd_optimal_bound(2.0, 3.0, 16)
        self.assertAlmostEqual(eta_s, 1.0 / 6.0, places=14)
        self.assertAlmostEqual(reg_s, 24.0, places=14)
        lhs, rhs = adagrad_telescoping_sum([1.0, 4.0, 0.5, 9.0, 2.0], init_s0=0.25)
        self.assertLessEqual(lhs, rhs + 1e-12)
        # S_1 = 0 (a_0 = 0, S_0 = 0) violates the positivity hypothesis
        with self.assertRaises(ValueError):
            adagrad_telescoping_sum([0.0, 1.0])
        with self.assertRaises(ValueError):
            ogd_optimal_bound(0.0, 1.0, 10)
        with self.assertRaises(ValueError):
            adagrad_telescoping_sum([])
        with self.assertRaises(ValueError):
            ogd_run(lambda t, x: x, (F(0),), [F(0)])
        with self.assertRaises(ValueError):
            ogd_run(lambda t, x: x, (F(9),), [F(1)], F(1))
        with self.assertRaises(ValueError):
            strongly_convex_regret_ceiling([F(1)], F(0))
        with self.assertRaises(ValueError):
            harmonic_number(-1)
        with self.assertRaises(ValueError):
            ogd_ceiling(F(1), F(0), [])

    def test_optimal_step_minimises_ceiling_on_grid(self) -> None:
        d, g, t = F(2), F(3), 16  # sqrt T = 4
        eta_star = d / (g * 4)
        best = d * d / (2 * eta_star) + eta_star / 2 * t * g * g
        self.assertEqual(best, d * g * 4)
        for k in range(1, 40):
            eta = F(k, 100)
            self.assertGreaterEqual(d * d / (2 * eta) + eta / 2 * t * g * g, best)
            if eta != eta_star:
                self.assertGreater(d * d / (2 * eta) + eta / 2 * t * g * g, best)


if __name__ == "__main__":
    unittest.main()
