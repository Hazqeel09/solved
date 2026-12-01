"""Tests for Bregman three-point identity, Hoeffding MGF, Hedge regret, and curvature greedy."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.mirror_descent import (
    bregman_divergence,
    curvature_greedy_ratios,
    hedge_run,
    hoeffding_log_mgf,
    kl_mirror_update,
)


class MirrorDescentTests(unittest.TestCase):
    def test_bregman_three_point_identity_exact(self) -> None:
        # Quadratic potential psi(x) = (1/2) ||x||^2 with grad(x) = x
        def psi(v: list[Fraction]) -> Fraction:
            return sum(a * a for a in v) / 2

        def grad(v: list[Fraction]) -> list[Fraction]:
            return list(v)

        x = [Fraction(1, 2), Fraction(-3, 4), Fraction(2)]
        y = [Fraction(-1, 3), Fraction(5, 6), Fraction(1, 2)]
        z = [Fraction(2, 5), Fraction(1, 5), Fraction(-1)]
        lhs = (
            bregman_divergence(psi, grad, x, y)
            + bregman_divergence(psi, grad, y, z)
            - bregman_divergence(psi, grad, x, z)
        )
        rhs = sum((zi - yi) * (xi - yi) for xi, yi, zi in zip(x, y, z, strict=True))
        self.assertEqual(lhs, rhs)

    def test_hoeffding_log_mgf_and_hedge_regret(self) -> None:
        probs = [0.2, 0.3, 0.5]
        vals = [0.0, 0.4, 1.0]
        for s in (-4.0, -1.0, 0.0, 0.5, 2.5, 6.0):
            self.assertLessEqual(hoeffding_log_mgf(probs, vals, s), s * s / 8.0 + 1e-15)

        losses = [
            [0.9, 0.1, 0.5],
            [0.8, 0.2, 0.4],
            [0.1, 0.9, 0.3],
            [0.7, 0.3, 0.2],
            [0.6, 0.4, 0.1],
        ]
        eta_opt = math.sqrt(8.0 * math.log(3.0) / len(losses))
        res = hedge_run(losses, eta_opt)
        self.assertLessEqual(res["regret"], res["bound"] + 1e-12)
        self.assertAlmostEqual(
            res["bound"], math.sqrt(len(losses) * math.log(3.0) / 2.0), places=12
        )

    def test_kl_mirror_step_optimality(self) -> None:
        prior = [0.2, 0.5, 0.3]
        grad = [0.8, -0.4, 0.2]
        eta = 1.5
        p_star, min_obj = kl_mirror_update(prior, grad, eta)
        self.assertAlmostEqual(sum(p_star), 1.0, places=15)
        for p in ([0.3, 0.4, 0.3], [0.1, 0.8, 0.1], p_star):
            obj = sum(pi * gi for pi, gi in zip(p, grad, strict=True)) + (1.0 / eta) * sum(
                pi * math.log(pi / qi) for pi, qi in zip(p, prior, strict=True)
            )
            kl_excess = (1.0 / eta) * sum(
                pi * math.log(pi / ps) for pi, ps in zip(p, p_star, strict=True)
            )
            self.assertAlmostEqual(obj, min_obj + kl_excess, places=12)
            self.assertGreaterEqual(obj, min_obj - 1e-12)

    def test_conforti_cornuejols_curvature_bounds(self) -> None:
        # At c = 1, recovers Nemhauser-Wolsey-Fisher 1 - 1/e
        fin_1, cont_1 = curvature_greedy_ratios(5, Fraction(1))
        self.assertAlmostEqual(cont_1, 1.0 - math.exp(-1.0), places=12)
        self.assertGreaterEqual(float(fin_1), cont_1)
        # Low curvature c = 1/4 strictly improves over 1 - 1/e
        fin_low, cont_low = curvature_greedy_ratios(5, Fraction(1, 4))
        self.assertGreater(cont_low, 1.0 - math.exp(-1.0))
        self.assertGreaterEqual(float(fin_low), cont_low)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            hoeffding_log_mgf([0.5, 0.5], [0.0, 1.5], 1.0)
        with self.assertRaises(ValueError):
            hedge_run([[0.5, 0.2]], 0.0)
        with self.assertRaises(ValueError):
            kl_mirror_update([0.0, 1.0], [1.0, 1.0], 1.0)
        with self.assertRaises(ValueError):
            curvature_greedy_ratios(3, Fraction(0))


if __name__ == "__main__":
    unittest.main()
