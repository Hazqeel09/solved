"""Edge-case and exact-oracle tests for anytime e-values, e-BH, and winner's curse."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.anytime_evalue import (
    arnold_groeneveld_selection_audit,
    ebh_fdr_certificate_exact,
    ebh_rejected_set_exact,
    ebonferroni_fwer_certificate_exact,
    subgaussian_selection_ceiling,
)


class AnytimeEValueTests(unittest.TestCase):
    def test_ebh_arbitrary_dependence_exact_control(self) -> None:
        # 4 hypotheses: H0 = {0, 1, 2} (perfectly correlated / adversarially dependent),
        # hypothesis 3 is non-null.
        probs = [Fraction(1, 4)] * 4
        # Each null has E[E_k] = 1, strongly dependent across outcomes
        e_mat = [
            [4, 0, 0, 0],
            [4, 0, 0, 0],
            [0, 4, 0, 0],
            [10, 10, 10, 10],
        ]
        cert = ebh_fdr_certificate_exact(probs, e_mat, [0, 1, 2], Fraction(1, 2))
        self.assertLessEqual(cert.exact_fdr, cert.theoretical_ceiling)
        self.assertEqual(cert.theoretical_ceiling, Fraction(3, 8))
        self.assertLessEqual(cert.theoretical_ceiling, cert.alpha)

    def test_ebh_tightness_all_null_witness(self) -> None:
        # K=2 both null, alpha=1/2, E = (2, 2) with prob 1/2 else (0, 0) -> exact FDR = alpha!
        probs = [Fraction(1, 2), Fraction(1, 2)]
        e_mat = [[2, 0], [2, 0]]
        cert = ebh_fdr_certificate_exact(probs, e_mat, [0, 1], Fraction(1, 2))
        self.assertEqual(cert.exact_fdr, Fraction(1, 2))
        self.assertEqual(cert.exact_fdr, cert.theoretical_ceiling)

    def test_ebh_empty_rejection(self) -> None:
        self.assertEqual(ebh_rejected_set_exact([1, 1, 1], Fraction(1, 10)), [])

    def test_ebonferroni_fwer_and_ebh_dominance(self) -> None:
        probs = [Fraction(1, 4)] * 4
        e_mat = [
            [4, 0, 0, 0],
            [4, 0, 0, 0],
            [0, 4, 0, 0],
            [10, 10, 10, 10],
        ]
        fwer, ceiling, ebh_dom = ebonferroni_fwer_certificate_exact(
            probs, e_mat, [0, 1, 2], Fraction(1, 2)
        )
        self.assertLessEqual(fwer, ceiling)
        self.assertEqual(ceiling, Fraction(3, 8))
        self.assertTrue(ebh_dom)
        # Disjoint null spikes attain exact FWER = alpha * |H0| / K
        e_tight = [[4, 0, 0, 0], [0, 4, 0, 0]]
        fwer_t, ceil_t, dom_t = ebonferroni_fwer_certificate_exact(
            probs, e_tight, [0, 1], Fraction(1, 2)
        )
        self.assertEqual(fwer_t, Fraction(1, 2))
        self.assertEqual(fwer_t, ceil_t)
        self.assertTrue(dom_t)

    def test_arnold_groeneveld_sharp_attainment(self) -> None:
        # K=2 exact equality: Z1 = +1/-1, Z2 = -1/+1 -> E[max] = 1 = sigma*sqrt(2-1)
        probs2 = [Fraction(1, 2), Fraction(1, 2)]
        exp_max2, var2, sq_ceil2 = arnold_groeneveld_selection_audit(probs2, [[1, -1], [-1, 1]])
        self.assertEqual(exp_max2, Fraction(1))
        self.assertEqual(var2, Fraction(1))
        self.assertEqual(exp_max2 * exp_max2, sq_ceil2)
        # K=3 exact sharp attainment! Each Z_k takes +(K-1) on omega=k (prob 1/K) and -1 else:
        # mean = 0, var = ((K-1)^2 + (K-1)*1)/K = K-1, max_k Z_k = K-1 always!
        # E[max]^2 = (K-1)^2 == (K-1) * var!!
        probs3 = [Fraction(1, 3)] * 3
        z3 = [[2, -1, -1], [-1, 2, -1], [-1, -1, 2]]
        exp_max3, var3, sq_ceil3 = arnold_groeneveld_selection_audit(probs3, z3)
        self.assertEqual(exp_max3, Fraction(2))
        self.assertEqual(var3, Fraction(2))
        self.assertEqual(exp_max3 * exp_max3, sq_ceil3)
        # K=1 trivial case
        exp_max1, var1, sq_ceil1 = arnold_groeneveld_selection_audit(probs2, [[1, -1]])
        self.assertEqual(exp_max1, Fraction(0))
        self.assertEqual(var1, Fraction(1))
        self.assertEqual(sq_ceil1, Fraction(0))

    def test_subgaussian_ceiling(self) -> None:
        self.assertEqual(subgaussian_selection_ceiling(1, 2.0), 0.0)
        self.assertAlmostEqual(
            subgaussian_selection_ceiling(10, 1.5), 1.5 * math.sqrt(2.0 * math.log(10)), places=12
        )

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            ebh_fdr_certificate_exact([Fraction(1, 2)], [[1]], [0], Fraction(1, 2))
        with self.assertRaises(ValueError):
            ebh_fdr_certificate_exact([Fraction(1)], [[2]], [0], Fraction(1, 2))
        with self.assertRaises(ValueError):
            ebonferroni_fwer_certificate_exact([Fraction(1)], [[2]], [0], Fraction(1, 2))
        with self.assertRaises(ValueError):
            arnold_groeneveld_selection_audit([Fraction(1)], [[1]])
        with self.assertRaises(ValueError):
            subgaussian_selection_ceiling(0, 1.0)


if __name__ == "__main__":
    unittest.main()
