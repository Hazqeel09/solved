"""Edge-case and exact-oracle tests for online e-LOND FDR, Amdahl, Roofline, and halving."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.online_elond import (
    amdahl_speedup_exact,
    elond_fdr_certificate_exact,
    elond_trajectory_exact,
    roofline_latency_exact,
    successive_halving_budget_exact,
)


class OnlineELondTests(unittest.TestCase):
    def test_elond_arbitrary_dependence_fdr_and_bonferroni_dominance(self) -> None:
        # Horizon T=3: t=0 non-null (always E=20), t=1,2 dependent nulls (E[E_t]=1)
        probs = [Fraction(1, 4)] * 4
        gammas = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        alpha = Fraction(1, 2)
        e_mat = [
            [20, 20, 20, 20],  # t=0 non-null, always rejected => R_prev jumps to 1!
            [4, 0, 0, 0],  # t=1 null: Bonferroni needs 1/(0.5*0.25)=8, e-LOND needs 4!
            [4, 0, 0, 0],  # t=2 null: correlated with t=1!
        ]
        cert = elond_fdr_certificate_exact(probs, e_mat, gammas, [1, 2], alpha)
        self.assertEqual(cert.null_discount_ceiling, Fraction(1, 4))
        self.assertLessEqual(cert.exact_fdr, cert.null_discount_ceiling)
        self.assertLessEqual(cert.exact_fdr, alpha)
        # Verify e-LOND rejects at t=1 on outcome 0 (strictly beating online Bonferroni)
        traj0 = elond_trajectory_exact([20, 4, 4], gammas, alpha)
        self.assertEqual(traj0, [True, True, True])

    def test_amdahl_speedup_ceiling(self) -> None:
        # 50% serial (p = 1/2): ceiling is 2x
        s2 = amdahl_speedup_exact(Fraction(1, 2), Fraction(2))
        s100 = amdahl_speedup_exact(Fraction(1, 2), Fraction(100))
        self.assertEqual(s2, Fraction(4, 3))
        self.assertLess(s2, s100)
        self.assertLess(s100, Fraction(2))
        # p = 0 => speedup always 1
        self.assertEqual(amdahl_speedup_exact(0, 10), Fraction(1))

    def test_roofline_latency_and_ridge_point(self) -> None:
        # Peak = 1000 GFLOP/s, BW = 100 GB/s => ridge intensity I* = 10 FLOP/byte
        t_mem, ridge, reg_mem = roofline_latency_exact(400, 100, 1000, 100)
        self.assertEqual(ridge, Fraction(10))
        self.assertEqual(reg_mem, "memory-bound")
        self.assertEqual(t_mem, Fraction(1))
        t_comp, _, reg_comp = roofline_latency_exact(5000, 100, 1000, 100)
        self.assertEqual(reg_comp, "compute-bound")
        self.assertEqual(t_comp, Fraction(5))

    def test_successive_halving_budget(self) -> None:
        tot, final_b = successive_halving_budget_exact(4, 16, Fraction(10))
        self.assertEqual(tot, Fraction(640))
        self.assertEqual(final_b, Fraction(80))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            elond_trajectory_exact([1, 1], [Fraction(2, 3), Fraction(2, 3)], Fraction(1, 2))
        with self.assertRaises(ValueError):
            amdahl_speedup_exact(1, 2)
        with self.assertRaises(ValueError):
            roofline_latency_exact(10, 0, 100, 10)
        with self.assertRaises(ValueError):
            successive_halving_budget_exact(0, 4, 1)


if __name__ == "__main__":
    unittest.main()
