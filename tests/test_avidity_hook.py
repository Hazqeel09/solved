"""Exact unit tests for ternary Hook-effect and multivalent avidity barriers (Entry 24)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.avidity_hook import (
    bivalent_avidity_exact,
    bivalent_selectivity_exact,
    chelate_fraction_exact,
    cooperativity_threshold_exact,
    hook_asym_param_rational,
    hook_cosh_threshold_exact,
    keff_exact,
    keff_peak_rational,
    multivalent_kd_exact,
    ternary_conc_float,
    ternary_universal_ceiling_exact,
)


class AvidityHookTests(unittest.TestCase):
    def test_ternary_hook_peak_symmetry_and_ceiling(self) -> None:
        # Rational squares: K1 = 4, K2 = 9 => L* = 6, (sqrt K1 + sqrt K2)^2 = 25
        sqrt_k1, sqrt_k2 = Fraction(2), Fraction(3)
        k1, k2 = sqrt_k1**2, sqrt_k2**2
        alpha = Fraction(50)
        l_star = sqrt_k1 * sqrt_k2
        peak = keff_peak_rational(alpha, sqrt_k1, sqrt_k2)
        self.assertEqual(peak, Fraction(2))
        self.assertEqual(keff_exact(alpha, k1, k2, l_star), peak)

        # Exact log-symmetry: L* * r and L* / r give identical K_eff and ternary concentration
        for ratio in [Fraction(2), Fraction(5, 2), Fraction(7), Fraction(100, 3)]:
            left = keff_exact(alpha, k1, k2, l_star / ratio)
            right = keff_exact(alpha, k1, k2, l_star * ratio)
            self.assertEqual(left, right)
            self.assertLess(left, peak)

        # Finite-concentration Douglass root solves mass action and respects universal ceiling
        a_tot, b_tot = Fraction(1, 2), Fraction(3)
        ceil = ternary_universal_ceiling_exact(peak, a_tot, b_tot)
        # kappa* max(A, B) / (1 + kappa* max(A, B)) = 6 / 7
        self.assertEqual(ceil, Fraction(6, 7))
        x_peak = ternary_conc_float(float(peak), float(a_tot), float(b_tot))
        self.assertAlmostEqual(
            x_peak, float(peak) * (float(a_tot) - x_peak) * (float(b_tot) - x_peak), places=12
        )
        self.assertLessEqual(x_peak / float(min(a_tot, b_tot)), float(ceil) + 1e-15)
        for mult in [0.1, 0.5, 2.0, 10.0]:
            k_val = float(
                keff_exact(alpha, k1, k2, l_star * Fraction(mult).limit_denominator(1000))
            )
            x_val = ternary_conc_float(k_val, float(a_tot), float(b_tot))
            self.assertLess(x_val, x_peak)

        # Symmetric A = B exact closed form
        a_sym = 2.0
        x_sym = ternary_conc_float(float(peak), a_sym, a_sym)
        expected_sym = (2 * float(peak) * a_sym + 1 - math.sqrt(4 * float(peak) * a_sym + 1)) / (
            2 * float(peak) * a_sym
        )
        self.assertAlmostEqual(x_sym / a_sym, expected_sym, places=14)

    def test_hook_window_width_and_cooperativity_threshold(self) -> None:
        # Equal affinities K1 = K2 = 1 => rho = 2, half-max cosh threshold = 3
        self.assertEqual(hook_asym_param_rational(Fraction(1), Fraction(1)), Fraction(2))
        self.assertEqual(
            hook_cosh_threshold_exact(Fraction(1), Fraction(1), Fraction(1, 2)), Fraction(3)
        )

        # Asymmetric K1 = 1, K2 = 16 => rho = 17/4 > 2, wider relative half-max window
        rho_asym = hook_asym_param_rational(Fraction(1), Fraction(4))
        self.assertEqual(rho_asym, Fraction(17, 4))
        cosh_half = hook_cosh_threshold_exact(Fraction(1), Fraction(4), Fraction(1, 2))
        self.assertEqual(cosh_half, Fraction(33, 8))
        self.assertGreater(cosh_half, 3)

        # Verify exact cosh identity numerically across u
        u = math.acosh(float(cosh_half))
        l_star = 4.0
        k_at_u = (
            float(Fraction(10))
            * (l_star * math.exp(u))
            / ((1.0 + l_star * math.exp(u)) * (16.0 + l_star * math.exp(u)))
        )
        k_peak = 10.0 / 25.0
        self.assertAlmostEqual(k_at_u, 0.5 * k_peak, places=13)

        # Cooperativity threshold alpha >= kappa_0 * (sqrt K1 + sqrt K2)^2
        alpha_min = cooperativity_threshold_exact(Fraction(3, 5), Fraction(2), Fraction(3))
        self.assertEqual(alpha_min, Fraction(15))
        self.assertEqual(keff_peak_rational(alpha_min, Fraction(2), Fraction(3)), Fraction(3, 5))

    def test_bivalent_chelate_avidity_and_hook_ceiling(self) -> None:
        kd = Fraction(10)
        # Statistical regime: Ceff = 5 <= 2*Kd => beta = 5/2 <= 4, chelate peak = 5/45 = 1/9 < 1/2
        stat = bivalent_avidity_exact(kd, Fraction(5))
        self.assertEqual(stat.kd_app, Fraction(4))
        self.assertEqual(stat.avidity_beta, Fraction(5, 2))
        self.assertEqual(stat.chelate_peak, Fraction(1, 9))
        self.assertFalse(stat.exceeds_half_chelate)

        # Boundary Ceff = 4*Kd => chelate peak = 1/2 exactly (not strictly > 1/2)
        boundary = bivalent_avidity_exact(kd, Fraction(40))
        self.assertEqual(boundary.chelate_peak, Fraction(1, 2))
        self.assertFalse(boundary.exceeds_half_chelate)

        # Quadratic chelate regime: Ceff = 100 > 4*Kd => chelate peak = 100/140 = 5/7 > 1/2
        strong = bivalent_avidity_exact(kd, Fraction(100))
        self.assertEqual(strong.avidity_beta, Fraction(12))
        self.assertEqual(strong.chelate_peak, Fraction(5, 7))
        self.assertTrue(strong.exceeds_half_chelate)
        self.assertGreaterEqual(strong.kd_app, kd**2 / (2 * Fraction(100)))
        self.assertLess(strong.kd_app, kd**2 / Fraction(100))

        # Unique peak of chelate_fraction_exact at L = Kd
        self.assertEqual(chelate_fraction_exact(kd, Fraction(100), kd), strong.chelate_peak)
        for ligand in [Fraction(1), Fraction(5), Fraction(9), Fraction(11), Fraction(50)]:
            self.assertLess(chelate_fraction_exact(kd, Fraction(100), ligand), strong.chelate_peak)

    def test_avidity_selectivity_amplification_and_midpoint(self) -> None:
        # Rational squares K1 = 1, K2 = 9 => S_mono = 9, S_mono^2 = 81, log-midpoint at Ceff = 6
        k1, k2 = Fraction(1), Fraction(9)
        for ceff in [Fraction(1, 10), Fraction(1), Fraction(6), Fraction(18), Fraction(500)]:
            res = bivalent_selectivity_exact(k1, k2, ceff)
            self.assertEqual(res.s_mono, Fraction(9))
            self.assertGreater(res.s_biv, res.s_mono)
            self.assertLess(res.s_biv, res.s_quad_ceiling)
            self.assertEqual(res.linear_gain_fraction, ceff / (ceff + 2 * k2))

        # Exact log-selectivity midpoint: Ceff = 2 * sqrt(K1 * K2) = 6 => S_biv = 27 = 9^(3/2)
        mid = bivalent_selectivity_exact(k1, k2, Fraction(6))
        self.assertEqual(mid.s_biv, Fraction(27))
        self.assertEqual(mid.s_biv**2, mid.s_mono**3)

        # 50% linear selectivity boost requires Ceff = 2 * K2 = 18 (off-target scale!)
        half_lin = bivalent_selectivity_exact(k1, k2, 2 * k2)
        self.assertEqual(half_lin.linear_gain_fraction, Fraction(1, 2))
        self.assertEqual(half_lin.s_biv, Fraction(45))

    def test_multivalent_chelate_threshold_and_scaling(self) -> None:
        kd1, kd2 = Fraction(2), Fraction(6)
        # Below threshold Ceff = 1 < Kd1: multivalency worsens Kd
        self.assertGreater(multivalent_kd_exact(kd1, Fraction(1), 4), kd1)
        # At threshold Ceff = Kd1: invariant
        self.assertEqual(multivalent_kd_exact(kd1, kd1, 4), kd1)
        # Above threshold Ceff = 10 > Kd1: strict improvement and S_m = S_mono^m
        ceff = Fraction(10)
        for m in [2, 3, 5]:
            km1 = multivalent_kd_exact(kd1, ceff, m)
            km2 = multivalent_kd_exact(kd2, ceff, m)
            self.assertLess(km1, kd1)
            self.assertEqual(km2 / km1, (kd2 / kd1) ** m)
            per_arm = -math.log(float(km1 / kd1)) / m
            self.assertAlmostEqual(per_arm, ((m - 1) / m) * math.log(float(ceff / kd1)), places=14)
            self.assertLess(per_arm, math.log(float(ceff / kd1)))

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            keff_exact(Fraction(0), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            hook_cosh_threshold_exact(Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            bivalent_selectivity_exact(Fraction(5), Fraction(5), Fraction(10))
        with self.assertRaises(ValueError):
            multivalent_kd_exact(Fraction(1), Fraction(2), 0)


if __name__ == "__main__":
    unittest.main()
