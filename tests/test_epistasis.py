"""Exact unit tests for Walsh-Hadamard epistasis and spectral ruggedness barriers (Entry 18)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.epistasis import analyze_landscape_exact, walsh_spin, walsh_transform_exact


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

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            analyze_landscape_exact(0, [Fraction(1)])
        with self.assertRaises(ValueError):
            analyze_landscape_exact(2, [Fraction(1), Fraction(2), Fraction(3)])
        with self.assertRaises(ValueError):
            walsh_transform_exact(2, [Fraction(1)])


if __name__ == "__main__":
    unittest.main()
