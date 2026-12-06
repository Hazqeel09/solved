"""Exact tests for solved.smooth_pl_opt (rational runs on diagonal quadratics)."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.smooth_pl_opt import (
    descent_decrease,
    descent_lemma_guarantee,
    exact_sqrt,
    gd_run,
    iterations_for_accuracy,
    nesterov_lyapunov,
    nesterov_run,
    pl_holds,
    quad_grad,
    quad_value,
    smooth_descent_factor,
    sq_norm,
    step_amplification,
)

F = Fraction


def _rand_spectrum(rng: random.Random, dim: int) -> list[Fraction]:
    return [F(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(dim)]


def _rand_point(rng: random.Random, dim: int) -> list[Fraction]:
    return [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(dim)]


class DescentLemmaTests(unittest.TestCase):
    def test_descent_lemma_for_all_steps_random(self) -> None:
        rng = random.Random(10)
        for _ in range(200):
            lams = _rand_spectrum(rng, rng.randint(1, 4))
            x = _rand_point(rng, len(lams))
            step = F(rng.randint(0, 40), 20) / max(lams)  # step in [0, 2/L]
            self.assertGreaterEqual(
                descent_decrease(lams, x, step), descent_lemma_guarantee(lams, x, step)
            )

    def test_step_one_over_L_decrease_is_at_least_half_gradient_norm_over_L(self) -> None:
        rng = random.Random(11)
        for _ in range(100):
            lams = _rand_spectrum(rng, 3)
            x = _rand_point(rng, 3)
            big_l = max(lams)
            self.assertGreaterEqual(
                descent_decrease(lams, x, 1 / big_l), sq_norm(quad_grad(lams, x)) / (2 * big_l)
            )

    def test_descent_lemma_is_equality_on_a_one_dimensional_quadratic(self) -> None:
        # f = (L/2) x^2 with a single eigenvalue: the lemma holds with equality for every step.
        lams = [F(3)]
        for step in (F(0), F(1, 7), F(1, 3), F(2, 3), F(5, 4)):
            x = [F(2)]
            self.assertEqual(
                descent_decrease(lams, x, step), descent_lemma_guarantee(lams, x, step)
            )

    def test_descent_lemma_can_be_slack(self) -> None:
        lams = [F(1), F(8)]
        x = [F(1), F(1)]
        self.assertGreater(
            descent_decrease(lams, x, F(1, 8)), descent_lemma_guarantee(lams, x, F(1, 8))
        )

    def test_scalar_step_factor_maximum(self) -> None:
        for lip in (F(1), F(4), F(7, 3)):
            best = smooth_descent_factor(lip, 1 / lip)
            self.assertEqual(best[0], best[1])
            for eta in (F(0), 1 / (3 * lip), 1 / (2 * lip), 3 / (2 * lip), 2 / lip, 3 / lip):
                f, opt = smooth_descent_factor(lip, eta)
                self.assertLessEqual(f, opt)
                self.assertEqual(f == opt, eta == 1 / lip)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            smooth_descent_factor(F(0), F(1))
        with self.assertRaises(ValueError):
            gd_run([F(1), F(-1)], [F(1), F(1)], F(1, 2), 3)
        with self.assertRaises(ValueError):
            quad_value([F(1)], [F(1), F(2)])
        with self.assertRaises(ValueError):
            gd_run([F(1)], [F(1)], F(1), -1)
        with self.assertRaises(ValueError):
            step_amplification(F(0), F(1))


class PLConvergenceTests(unittest.TestCase):
    def test_pl_inequality_holds_on_quadratics(self) -> None:
        rng = random.Random(12)
        for _ in range(100):
            lams = _rand_spectrum(rng, 3)
            self.assertTrue(pl_holds(lams, _rand_point(rng, 3)))

    def test_gd_linear_rate_exact(self) -> None:
        rng = random.Random(13)
        for _ in range(30):
            lams = _rand_spectrum(rng, rng.randint(1, 4))
            mu, big_l = min(lams), max(lams)
            x0 = _rand_point(rng, len(lams))
            xs = gd_run(lams, x0, 1 / big_l, 12)
            f0 = quad_value(lams, x0)
            for k, xk in enumerate(xs):
                self.assertLessEqual(quad_value(lams, xk), (1 - mu / big_l) ** k * f0)

    def test_exact_rate_in_smallest_eigendirection_is_squared_pl_rate(self) -> None:
        # on the mu-eigenvector f(x_k) = (1 - mu/L)^{2k} f(x_0): the PL bound (1 - mu/L)^k is slack here.
        lams = [F(1), F(4)]
        xs = gd_run(lams, [F(1), F(0)], F(1, 4), 6)
        for k, xk in enumerate(xs):
            self.assertEqual(quad_value(lams, xk), F(3, 4) ** (2 * k) * F(1, 2))

    def test_start_at_minimizer_and_equal_eigenvalues(self) -> None:
        lams = [F(2), F(2)]
        self.assertTrue(all(sq_norm(x) == 0 for x in gd_run(lams, [F(0), F(0)], F(1, 2), 3)))
        # kappa = 1: step 1/L reaches the minimizer in one step.
        self.assertEqual(gd_run(lams, [F(3), F(-5)], F(1, 2), 1)[1], [F(0), F(0)])

    def test_step_above_two_over_L_diverges_below_does_not(self) -> None:
        big_l = F(3)
        for eta, grows in (
            (F(2, 3) * F(9, 10), False),
            (F(2, 3), False),
            (F(2, 3) * F(11, 10), True),
        ):
            amp = step_amplification(big_l, eta)
            self.assertEqual(amp > 1, grows)
            xs = gd_run([big_l], [F(1)], eta, 8)
            self.assertEqual(abs(xs[-1][0]) > 1, grows)
        # exactly 2/L: |x| neither grows nor shrinks.
        self.assertEqual(step_amplification(big_l, F(2, 3)), 1)

    def test_iteration_count(self) -> None:
        # exp(-k/kappa) <= eps  iff  k >= kappa ln(1/eps); check both sides of the threshold.
        for kappa, eps in ((F(10), F(1, 1000)), (F(1), F(1, 2)), (F(7, 2), F(1, 100))):
            k = iterations_for_accuracy(kappa, eps)
            self.assertLessEqual(math.exp(-k / float(kappa)), float(eps) * (1 + 1e-12))
            if k > 0:
                self.assertGreater(math.exp(-(k - 1) / float(kappa)), float(eps))
        with self.assertRaises(ValueError):
            iterations_for_accuracy(F(10), F(1))


class NesterovTests(unittest.TestCase):
    SPECTRA = (
        [F(1), F(4)],  # kappa = 4, tau = 1/2
        [F(1, 4), F(1, 2), F(1)],  # kappa = 4
        [F(1), F(2), F(9)],  # kappa = 9, tau = 1/3
        [F(4), F(4)],  # kappa = 1: tau = 1
        [F(1, 9), F(25, 9), F(1, 3)],  # kappa = 25, tau = 1/5
    )

    def test_lyapunov_decrease_exact(self) -> None:
        rng = random.Random(14)
        for lams in self.SPECTRA:
            mu, big_l = min(lams), max(lams)
            tau = exact_sqrt(mu / big_l)
            for _ in range(5):
                x0 = _rand_point(rng, len(lams))
                xs, vs = nesterov_run(lams, x0, 10)
                phi = [nesterov_lyapunov(lams, x, v) for x, v in zip(xs, vs)]
                for k in range(10):
                    self.assertLessEqual(phi[k + 1], (1 - tau) * phi[k])
                for k in range(11):
                    self.assertLessEqual(quad_value(lams, xs[k]), (1 - tau) ** k * phi[0])

    def test_accelerated_beats_gradient_descent_bound(self) -> None:
        # kappa = 100: Nesterov rate (1 - 1/10)^k vs GD rate (1 - 1/100)^k.
        lams = [F(1, 100), F(1)]
        tau = exact_sqrt(F(1, 100))
        x0 = [F(1), F(1)]
        k = 150
        xs, _ = nesterov_run(lams, x0, k)
        bound_nes = (1 - tau) ** k * (quad_value(lams, x0) + F(1, 200) * sq_norm(x0))
        self.assertLessEqual(quad_value(lams, xs[k]), bound_nes)
        self.assertLess(bound_nes, (1 - F(1, 100)) ** k * quad_value(lams, x0))

    def test_actual_iterates_are_faster_than_gd_in_the_hard_direction(self) -> None:
        lams = [F(1, 100), F(1)]
        x0 = [F(1), F(0)]
        gd = gd_run(lams, x0, F(1), 60)
        nes, _ = nesterov_run(lams, x0, 60)
        self.assertLess(quad_value(lams, nes[60]), quad_value(lams, gd[60]))

    def test_irrational_tau_rejected(self) -> None:
        with self.assertRaises(ValueError):
            nesterov_run([F(1), F(2)], [F(1), F(1)], 3)
        with self.assertRaises(ValueError):
            exact_sqrt(F(-1))
        self.assertEqual(exact_sqrt(F(9, 16)), F(3, 4))

    def test_start_at_minimizer(self) -> None:
        xs, vs = nesterov_run([F(1), F(4)], [F(0), F(0)], 4)
        self.assertTrue(all(sq_norm(x) == 0 for x in xs + vs))


if __name__ == "__main__":
    unittest.main()
