"""Exact unit tests for Walsh-Hadamard epistasis and spectral ruggedness barriers (Entry 18)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.epistasis import (
    analyze_landscape_exact,
    has_neutral_edge,
    reciprocal_sign_epistatic_squares,
    walsh_spin,
    walsh_transform_exact,
)


class EpistasisTests(unittest.TestCase):
    def test_parseval_and_wt_extrapolation_quadratic_blowup(self) -> None:
        # Pure k-way parity interactions chi_T on L=4 for k = 2, 3, 4:
        # Irreducible epistatic floor = 1, WT single-mutant MSE = k^2 - k + 2!
        L = 4
        for mask, k in [(0b0011, 2), (0b0111, 3), (0b1111, 4)]:
            vals = [Fraction(walsh_spin(mask, x)) for x in range(1 << L)]
            rep = analyze_landscape_exact(L, vals)
            self.assertEqual(rep.l2_norm_sq, Fraction(1))
            self.assertEqual(rep.epistatic_var, Fraction(1))
            self.assertEqual(rep.wt_mse, Fraction(k * k - k + 2))
            self.assertEqual(rep.wt_mse, rep.epistatic_var + rep.wt_bias_penalty)
            self.assertEqual(rep.dirichlet_energy, Fraction(k))

    def test_dirichlet_epistasis_sandwich_and_general_landscape(self) -> None:
        # Arbitrary 3-locus landscape with mixed additive + pairwise + 3-way epistasis
        L = 3
        vals = [Fraction(v) for v in [10, 8, 9, 12, 7, 11, 6, 15]]
        rep = analyze_landscape_exact(L, vals)
        coeffs = walsh_transform_exact(L, vals)
        self.assertEqual(rep.l2_norm_sq, sum(c**2 for c in coeffs))
        self.assertEqual(rep.wt_mse, rep.epistatic_var + rep.wt_bias_penalty)
        # Sharp sandwich: V_epi <= E(f) - V(f) <= (L - 1) * V_epi
        excess = rep.dirichlet_energy - rep.total_var
        self.assertGreaterEqual(excess, rep.epistatic_var)
        self.assertLessEqual(excess, (L - 1) * rep.epistatic_var)

    def test_spectral_dirichlet_sign_epistasis_certificate(self) -> None:
        # 1. Sign-epistasis-free landscape (monotone with magnitude epistasis) MUST satisfy
        #    I_i(f) <= (M_i / 2) |f_hat({i})| and E(f) <= (M / 2) sum |f_hat({i})| <= (M sqrt(L)/2) sqrt(V_add)
        L = 3
        # f(x) = 1 + 2 x0 + 3 x1 + x2 + 4 x0 x1 (all single-mutant steps strictly positive)
        vals_mono = []
        for x in range(1 << L):
            b0, b1, b2 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1
            vals_mono.append(Fraction(1 + 2 * b0 + 3 * b1 + b2 + 4 * b0 * b1))
        rep_m = analyze_landscape_exact(L, vals_mono)
        coeffs_m = walsh_transform_exact(L, vals_mono)
        self.assertEqual(rep_m.sign_epistatic_loci, [])
        self.assertEqual(len(rep_m.strict_local_maxima), 1)
        max_step = max(
            abs(vals_mono[x ^ (1 << i)] - vals_mono[x])
            for i in range(L)
            for x in range(1 << L)
            if not ((x >> i) & 1)
        )
        l1_main = sum(abs(coeffs_m[1 << i]) for i in range(L))
        self.assertLessEqual(rep_m.dirichlet_energy, (max_step / 2) * l1_main)
        self.assertLessEqual(
            float(rep_m.dirichlet_energy),
            float(max_step) * math.sqrt(L) / 2.0 * math.sqrt(float(rep_m.additive_var)) + 1e-12,
        )

        # 2. Pure pairwise sign-epistatic landscape violates the sign-epistasis-free bound:
        #    E(f) = 2 > 0 = (M / 2) * sum |f_hat({i})| -> deterministically certifies sign epistasis!
        vals_se = [Fraction(walsh_spin(0b11, x)) for x in range(4)]
        rep_se = analyze_landscape_exact(2, vals_se)
        self.assertEqual(rep_se.dirichlet_energy, Fraction(2))
        self.assertEqual(rep_se.additive_var, Fraction(0))
        self.assertEqual(rep_se.sign_epistatic_loci, [0, 1])

    def test_multipeak_hamming_distance_forces_sign_epistasis(self) -> None:
        # 3-locus landscape with two antipodal strict local maxima at 000 and 111 (Hamming dist 3):
        # ALL 3 loci MUST exhibit strict sign epistasis!
        vals = [Fraction(v) for v in [10, 2, 2, 1, 2, 1, 1, 12]]
        rep = analyze_landscape_exact(3, vals)
        self.assertEqual(rep.strict_local_maxima, [0, 7])
        self.assertEqual(rep.sign_epistatic_loci, [0, 1, 2])

    def test_poelwijk_exhaustive_small_cubes(self) -> None:
        # Every injective landscape on Q_2 and Q_3 (all 24 and all 40320 orderings):
        # two strict local maxima => a reciprocally sign-epistatic square (Poelwijk et al. 2011).
        for L in (2, 3):
            for perm in itertools.permutations(range(1 << L)):
                vals = [Fraction(v) for v in perm]
                maxima = [
                    x for x in range(1 << L) if all(vals[x ^ (1 << i)] < vals[x] for i in range(L))
                ]
                if len(maxima) >= 2:
                    self.assertTrue(reciprocal_sign_epistatic_squares(L, vals), (L, perm))

    def test_poelwijk_random_generic_with_nonadjacent_ties(self) -> None:
        # Q_4 landscapes with values in a small range, keeping only those without neutral edges
        # (ties between non-adjacent genotypes are allowed).
        rng = random.Random(2011)
        L = 4
        checked = multi = 0
        for _ in range(20000):
            vals = [Fraction(rng.randint(0, 6)) for _ in range(1 << L)]
            if has_neutral_edge(L, vals):
                continue
            checked += 1
            maxima = [
                x for x in range(1 << L) if all(vals[x ^ (1 << i)] < vals[x] for i in range(L))
            ]
            if len(maxima) >= 2:
                multi += 1
                self.assertTrue(reciprocal_sign_epistatic_squares(L, vals))
        self.assertGreater(checked, 50)
        self.assertGreater(multi, 0)

    def test_neutral_edges_make_poelwijk_hypothesis_necessary(self) -> None:
        # Q_3 with f = 10 at 000 and 111, f = 1 elsewhere: two strict maxima, no strictly
        # reciprocal sign-epistatic square, and (of course) many neutral edges.
        vals = [Fraction(10)] + [Fraction(1)] * 6 + [Fraction(10)]
        rep = analyze_landscape_exact(3, vals)
        self.assertEqual(rep.strict_local_maxima, [0, 7])
        self.assertEqual(reciprocal_sign_epistatic_squares(3, vals), [])
        self.assertTrue(has_neutral_edge(3, vals))

    def test_rse_square_is_antipodal_peak_pair(self) -> None:
        # Q_2: reciprocal sign epistasis <=> two antipodal strict maxima (or two antipodal minima)
        for perm in itertools.permutations(range(4)):
            vals = [Fraction(v) for v in perm]
            rse = bool(reciprocal_sign_epistatic_squares(2, vals))
            diag_max = min(vals[0], vals[3]) > max(vals[1], vals[2]) or min(vals[1], vals[2]) > max(
                vals[0], vals[3]
            )
            self.assertEqual(rse, diag_max)

    def test_dirichlet_sandwich_extremal_pure_interactions(self) -> None:
        # f = chi_T: V_epi = 1 and E - V = |T| - 1; |T| = 2 attains the lower side, T = [L] the upper
        L = 5
        for mask in (0b00011, 0b10101, 0b11111):
            k = mask.bit_count()
            vals = [Fraction(walsh_spin(mask, x)) for x in range(1 << L)]
            rep = analyze_landscape_exact(L, vals)
            self.assertEqual(rep.epistatic_var, 1)
            self.assertEqual(rep.dirichlet_energy - rep.total_var, k - 1)
        vals2 = [Fraction(walsh_spin(0b00011, x)) for x in range(1 << L)]
        r2 = analyze_landscape_exact(L, vals2)
        self.assertEqual(r2.dirichlet_energy - r2.total_var, r2.epistatic_var)
        valsL = [Fraction(walsh_spin(0b11111, x)) for x in range(1 << L)]
        rL = analyze_landscape_exact(L, valsL)
        self.assertEqual(rL.dirichlet_energy - rL.total_var, (L - 1) * rL.epistatic_var)

    def test_additive_landscape_edge_cases(self) -> None:
        # purely additive: V_epi = 0, E = V, WT extrapolation exact
        vals = [Fraction(3 + 2 * (x & 1) - (x >> 1 & 1) + 5 * (x >> 2 & 1)) for x in range(8)]
        rep = analyze_landscape_exact(3, vals)
        self.assertEqual(rep.epistatic_var, 0)
        self.assertEqual(rep.dirichlet_energy, rep.total_var)
        self.assertEqual(rep.wt_mse, 0)
        self.assertEqual(reciprocal_sign_epistatic_squares(3, vals), [])
        # L = 1
        rep1 = analyze_landscape_exact(1, [Fraction(0), Fraction(1)])
        self.assertEqual(rep1.epistatic_var, 0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            analyze_landscape_exact(0, [Fraction(1)])
        with self.assertRaises(ValueError):
            analyze_landscape_exact(2, [Fraction(1), Fraction(2), Fraction(3)])
        with self.assertRaises(ValueError):
            walsh_transform_exact(2, [Fraction(1)])
        with self.assertRaises(ValueError):
            reciprocal_sign_epistatic_squares(2, [Fraction(1)])
        with self.assertRaises(ValueError):
            has_neutral_edge(0, [Fraction(1)])


if __name__ == "__main__":
    unittest.main()
