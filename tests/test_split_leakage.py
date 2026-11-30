"""Exact unit tests for scaffold-split leakage, Y-randomization, and AD minimax (Entry 32)."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.split_leakage import (
    kish_design_effect_exact,
    loo_leverage_residuals_exact,
    mcshane_envelope_exact,
    scaffold_leakage_exact,
)


class SplitLeakageTests(unittest.TestCase):
    def test_scaffold_leakage_chebyshev_and_jensen_floor(self) -> None:
        # Skewed Bemis-Murcko scaffold sizes with 80% random train split
        sizes = [1, 1, 2, 5, 11]  # N = 20, G = 5, mean m_bar = 4
        res = scaffold_leakage_exact(sizes, Fraction(4, 5))
        self.assertEqual(res.total_n, 20)
        self.assertEqual(res.mean_scaffold_size, Fraction(4))
        # Size-biased Chebyshev dominance, Jensen concavity ceiling on p_unif, and redundancy floor
        self.assertGreater(res.p_collision, res.p_uniform_cluster)
        self.assertLess(float(res.p_uniform_cluster), res.jensen_unif_ceiling)
        self.assertGreaterEqual(res.p_collision, res.redundancy_floor)
        self.assertEqual(res.redundancy_floor, Fraction(3, 5))
        # Over 87% of random-split test points collide with their own training scaffold!
        self.assertGreater(res.p_collision, Fraction(87, 100))

        # Equal scaffold sizes attain exact equality p_coll == p_unif == Jensen ceiling
        eq = scaffold_leakage_exact([4, 4, 4, 4], Fraction(1, 2))
        self.assertEqual(eq.p_collision, eq.p_uniform_cluster)
        self.assertEqual(eq.p_collision, Fraction(7, 8))
        self.assertAlmostEqual(float(eq.p_collision), eq.jensen_unif_ceiling, places=15)
        self.assertGreaterEqual(eq.p_collision, eq.redundancy_floor)

    def test_kish_design_effect_collapse(self) -> None:
        # G = 10 scaffolds of m = 5 molecules each (N = 50)
        deff0, neff0 = kish_design_effect_exact(10, 5, Fraction(0))
        self.assertEqual(deff0, Fraction(1))
        self.assertEqual(neff0, Fraction(50))

        deff_half, neff_half = kish_design_effect_exact(10, 5, Fraction(1, 2))
        self.assertEqual(deff_half, Fraction(3))
        self.assertEqual(neff_half, Fraction(50, 3))
        self.assertGreaterEqual(neff_half, Fraction(10))
        self.assertLessEqual(neff_half, Fraction(50))

        deff1, neff1 = kish_design_effect_exact(10, 5, Fraction(1))
        self.assertEqual(deff1, Fraction(5))
        self.assertEqual(neff1, Fraction(10))

    def test_mcshane_whitney_minimax_envelope(self) -> None:
        # 1D metric space with L = 2, training points (0 -> 1), (4 -> 5), query at z = 1 (dists 1, 3)
        env = mcshane_envelope_exact(
            [Fraction(1), Fraction(5)], [Fraction(1), Fraction(3)], Fraction(2)
        )
        # f_lo = max(1 - 2, 5 - 6) = -1; f_hi = min(1 + 2, 5 + 6) = 3; mid = 1; rad = 2 = L * d_min
        self.assertEqual(env.f_lower, Fraction(-1))
        self.assertEqual(env.f_upper, Fraction(3))
        self.assertEqual(env.f_midpoint, Fraction(1))
        self.assertEqual(env.minimax_radius, Fraction(2))
        self.assertLessEqual(env.minimax_radius, env.nearest_neighbor_bound)
        # Every alternative prediction yhat suffers worst-case error >= minimax_radius
        for yhat in [Fraction(-2), Fraction(0), Fraction(1), Fraction(2), Fraction(5)]:
            worst = max(abs(yhat - env.f_lower), abs(yhat - env.f_upper))
            self.assertGreaterEqual(worst, env.minimax_radius)

    def test_loo_leverage_identity_and_mse_optimism(self) -> None:
        y = [Fraction(2), Fraction(5), Fraction(9)]
        y_hat = [Fraction(21, 10), Fraction(46, 10), Fraction(85, 10)]
        h_diag = [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)]
        loo_res, train_sse, loo_sse = loo_leverage_residuals_exact(y, y_hat, h_diag)
        # Check pointwise inflation factor 1 / (1 - H_ii)
        self.assertEqual(loo_res[0], (y[0] - y_hat[0]) / Fraction(4, 5))
        self.assertEqual(loo_res[1], (y[1] - y_hat[1]) / Fraction(1, 2))
        self.assertEqual(loo_res[2], (y[2] - y_hat[2]) / Fraction(1, 5))
        # High leverage (0.8) inflates squared residual by 25x!
        self.assertGreater(loo_sse, train_sse)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            scaffold_leakage_exact([0, 2], Fraction(1, 2))
        with self.assertRaises(ValueError):
            kish_design_effect_exact(5, 2, Fraction(2))
        with self.assertRaises(ValueError):
            mcshane_envelope_exact(
                [Fraction(0), Fraction(10)], [Fraction(1), Fraction(1)], Fraction(1)
            )
        with self.assertRaises(ValueError):
            loo_leverage_residuals_exact([Fraction(1)], [Fraction(1)], [Fraction(1)])


if __name__ == "__main__":
    unittest.main()
