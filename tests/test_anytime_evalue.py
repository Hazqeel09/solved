"""Edge-case and exact-oracle tests for anytime e-values, e-BH, and winner's curse."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.anytime_evalue import (
    arnold_groeneveld_selection_audit,
    ebh_fdr_certificate_exact,
    ebh_rejected_set_bruteforce,
    ebh_rejected_set_exact,
    ebonferroni_fwer_certificate_exact,
    is_supermartingale_natural,
    subgaussian_selection_ceiling,
    ville_and_stopping_audit,
    winners_curse_extremal,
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

    def test_arnold_groeneveld_attainment_examples(self) -> None:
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

    def test_ebh_matches_bruteforce_largest_selfconsistent_set(self) -> None:
        # Independent oracle: the base e-BH set is the largest self-consistent subset.
        rng = random.Random(20261206)
        for _ in range(300):
            k = rng.randint(1, 6)
            es = [Fraction(rng.randint(0, 40), rng.randint(1, 4)) for _ in range(k)]
            alpha = Fraction(rng.randint(1, 9), 10)
            self.assertEqual(
                ebh_rejected_set_exact(es, alpha), ebh_rejected_set_bruteforce(es, alpha)
            )

    def test_ebh_fdr_exhaustive_small_configurations(self) -> None:
        # Every e-value matrix with entries in {0, 2, 6} on 3 equiprobable outcomes, K = 3,
        # H0 = {0, 1}: whenever E[E_k] <= 1 for nulls, FDR <= alpha * |H0| / K (all configs).
        probs = [Fraction(1, 3)] * 3
        values = (0, 2, 6)
        alpha = Fraction(1, 2)
        checked = 0
        max_ratio = Fraction(0)
        for rows in itertools.product(itertools.product(values, repeat=3), repeat=3):
            if sum(rows[0]) > 3 or sum(rows[1]) > 3:
                continue
            cert = ebh_fdr_certificate_exact(probs, rows, [0, 1], alpha)
            self.assertLessEqual(cert.exact_fdr, cert.theoretical_ceiling)
            max_ratio = max(max_ratio, cert.exact_fdr / cert.theoretical_ceiling)
            checked += 1
        self.assertGreater(checked, 100)
        # the bound is nearly met by some configuration (exact attainment: see
        # test_ebh_tightness_all_null_witness)
        self.assertGreaterEqual(max_ratio, Fraction(1, 2))
        self.assertLessEqual(max_ratio, 1)

    def test_ebh_all_selfconsistent_sets_obey_fdr_bound(self) -> None:
        # Wang-Ramdas Prop. 2 for arbitrary self-consistent sets: choose, per outcome, ANY
        # self-consistent set (not only the largest) and check FDR <= alpha * K0 / K.
        probs = [Fraction(1, 4)] * 4
        alpha = Fraction(2, 5)
        e_mat = [[4, 0, 0, 0], [0, 4, 0, 0], [0, 0, 4, 0], [10, 10, 10, 10]]
        k_total = 4
        nulls = {0, 1, 2}
        for choice in itertools.product(range(2), repeat=4):
            fdr = Fraction(0)
            for w in range(4):
                es = [e_mat[k][w] for k in range(k_total)]
                sc_sets = [
                    s
                    for r in range(0, k_total + 1)
                    for s in itertools.combinations(range(k_total), r)
                    if all(es[k] * alpha * len(s) >= k_total for k in s)
                ]
                rej = sc_sets[choice[w] % len(sc_sets)]
                if rej:
                    fdr += probs[w] * Fraction(len(set(rej) & nulls), len(rej))
            self.assertLessEqual(fdr, alpha * Fraction(3, 4))

    def test_winners_curse_extremal_attains_bound_for_every_k(self) -> None:
        for k in range(1, 9):
            for peak in (Fraction(0), Fraction(1), Fraction(7, 3)):
                probs, z = winners_curse_extremal(k, peak)
                exp_max, max_var, sq_ceiling = arnold_groeneveld_selection_audit(probs, z)
                if k >= 2:
                    self.assertEqual(exp_max, peak)
                    # sigma^2 = peak^2/(K-1): E[max]^2 = (K-1) sigma^2 exactly
                    self.assertEqual(max_var, peak * peak / (k - 1))
                    self.assertEqual(exp_max * exp_max, sq_ceiling)
                else:
                    self.assertEqual(exp_max, 0)
        with self.assertRaises(ValueError):
            winners_curse_extremal(0, 1)
        with self.assertRaises(ValueError):
            winners_curse_extremal(3, Fraction(-1))

    def test_ville_and_all_stopping_times_on_small_trees(self) -> None:
        # Multiplicative test martingale M_{t+1} = M_t * f, f in {0, 2} w.p. 1/2 each,
        # then a strict supermartingale variant (f in {0, 3/2}); depth 3, 8 paths.
        probs = [Fraction(1, 8)] * 8
        for up in (Fraction(2), Fraction(3, 2)):
            paths = []
            for bits in itertools.product((0, 1), repeat=3):
                m = [Fraction(1)]
                for b in bits:
                    m.append(m[-1] * (up if b else 0))
                paths.append(m)
            self.assertTrue(is_supermartingale_natural(probs, paths))
            for alpha in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
                ever, ville_rhs, best_e, best_p = ville_and_stopping_audit(probs, paths, alpha)
                self.assertLessEqual(ever, ville_rhs)  # Ville
                self.assertLessEqual(best_e, 1)  # optional stopping, ALL stopping times
                self.assertLessEqual(best_p, alpha)  # anytime validity of M_tau
                self.assertLessEqual(best_p, ever)
        # fair martingale: Ville is attained at alpha = 1/2 (P(max >= 2) = 1/2)
        paths = [[Fraction(1), Fraction(2) if b else Fraction(0)] for b in (0, 1)]
        ever, rhs, best_e, best_p = ville_and_stopping_audit(
            [Fraction(1, 2)] * 2, paths, Fraction(1, 2)
        )
        self.assertEqual((ever, rhs, best_e), (Fraction(1, 2), Fraction(1, 2), Fraction(1)))

    def test_supermartingale_check_and_validation(self) -> None:
        # E[M_1] = 3/2 > M_0 = 1: not a supermartingale
        bad = [[Fraction(1), Fraction(3)], [Fraction(1), Fraction(0)]]
        half = [Fraction(1, 2)] * 2
        self.assertFalse(is_supermartingale_natural(half, bad))
        with self.assertRaises(ValueError):
            ville_and_stopping_audit(half, bad, Fraction(1, 2))
        with self.assertRaises(ValueError):
            ville_and_stopping_audit(half, [[Fraction(-1), Fraction(0)]] * 2, Fraction(1, 2))
        with self.assertRaises(ValueError):
            ville_and_stopping_audit(half, [[Fraction(1)], [Fraction(1)]], Fraction(0))
        with self.assertRaises(ValueError):
            ebh_rejected_set_bruteforce([], Fraction(1, 2))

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
