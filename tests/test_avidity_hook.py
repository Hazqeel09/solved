"""Exact unit tests for ternary Hook-effect and multivalent avidity barriers."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.avidity_hook import (
    bivalent_avidity_exact,
    bivalent_partition_exact,
    bivalent_selectivity_exact,
    chelate_fraction_exact,
    cooperativity_threshold_exact,
    hook_asym_param_rational,
    hook_cosh_threshold_exact,
    keff_exact,
    keff_peak_rational,
    multivalent_kd_exact,
    multivalent_kd_stepwise,
    ternary_complex_bracket,
    ternary_conc_float,
    ternary_universal_ceiling_exact,
    total_ligand_from_free,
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


class SpeciesModelTests(unittest.TestCase):
    def test_bisection_matches_quadratic_root(self) -> None:
        rng = random.Random(4)
        for _ in range(40):
            alpha = Fraction(rng.randint(1, 40), rng.randint(1, 5))
            k1, k2 = Fraction(rng.randint(1, 20), 3), Fraction(rng.randint(1, 20), 3)
            a, b = Fraction(rng.randint(1, 30), 4), Fraction(rng.randint(1, 30), 4)
            ligand = Fraction(rng.randint(1, 60), 5)
            lo, hi = ternary_complex_bracket(alpha, k1, k2, a, b, ligand)
            kappa = float(keff_exact(alpha, k1, k2, ligand))
            self.assertLess(abs(ternary_conc_float(kappa, float(a), float(b)) - float(lo)), 1e-9)
            self.assertLess(hi - lo, Fraction(1, 10**15) * max(a, b))

    def test_species_mass_balance_identities(self) -> None:
        alpha, k1, k2 = Fraction(7), Fraction(2), Fraction(5)
        a_tot, b_tot, ligand = Fraction(3), Fraction(4), Fraction(3)
        lo, hi = ternary_complex_bracket(alpha, k1, k2, a_tot, b_tot, ligand, 200)
        x = (lo + hi) / 2
        a_free = (a_tot - x) * k1 / (k1 + ligand)
        b_free = (b_tot - x) * k2 / (k2 + ligand)
        tol = Fraction(1, 10**30)
        self.assertLess(abs(x - alpha * ligand * a_free * b_free / (k1 * k2)), tol)
        # the next two checks hold for any x (a, b are defined from x); only the first checks equilibrium
        self.assertLess(abs(a_tot - (a_free + a_free * ligand / k1 + x)), tol)
        self.assertLess(abs(b_tot - (b_free + b_free * ligand / k2 + x)), tol)
        total = total_ligand_from_free(alpha, k1, k2, a_tot, b_tot, ligand, 200)
        self.assertGreater(total, ligand + x)

    def test_total_ligand_scan_shows_hook_and_monotone_balance(self) -> None:
        # Empirical check (finite grid, not a proof): total ligand increases with free ligand and
        # the maximum of x over the grid sits at the total ligand of the free-ligand optimum.
        alpha, k1, k2 = Fraction(40), Fraction(4), Fraction(9)
        a_tot, b_tot = Fraction(1), Fraction(1)
        l_star = Fraction(6)
        grid = [l_star * Fraction(2) ** Fraction(j, 4) for j in range(-24, 25)]
        totals = [total_ligand_from_free(alpha, k1, k2, a_tot, b_tot, g, 60) for g in grid]
        self.assertEqual(totals, sorted(totals))
        xs = []
        for g in grid:
            lo, hi = ternary_complex_bracket(alpha, k1, k2, a_tot, b_tot, g, 60)
            xs.append((lo + hi) / 2)
        self.assertEqual(grid[xs.index(max(xs))], l_star)
        # free ligand is strictly below total ligand (depletion)
        self.assertTrue(all(t > g for t, g in zip(totals, grid, strict=True)))

    def test_bivalent_partition_low_ligand_limit(self) -> None:
        kd, ceff = Fraction(3), Fraction(11)
        k_app = bivalent_avidity_exact(kd, ceff).kd_app
        for ligand in (Fraction(1, 10), Fraction(1, 1000), Fraction(1, 10**6)):
            z = bivalent_partition_exact(kd, ceff, ligand)
            self.assertEqual((z - 1) / ligand, 1 / k_app + ligand / kd**2)
            self.assertEqual(
                chelate_fraction_exact(kd, ceff, ligand), (ligand / kd) * (ceff / kd) / z
            )

    def test_multivalent_stepwise_equals_closed_form(self) -> None:
        for m in range(1, 7):
            self.assertEqual(
                multivalent_kd_stepwise(Fraction(2), Fraction(10), m),
                multivalent_kd_exact(Fraction(2), Fraction(10), m),
            )
        # m = 2 stepwise value K_d^2 / C_eff exceeds the 4-state K_app
        self.assertGreater(
            multivalent_kd_stepwise(Fraction(3), Fraction(11), 2),
            bivalent_avidity_exact(Fraction(3), Fraction(11)).kd_app,
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ternary_complex_bracket(
                Fraction(1), Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(1)
            )
        with self.assertRaises(ValueError):
            bivalent_partition_exact(Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            multivalent_kd_stepwise(Fraction(1), Fraction(1), 0)


if __name__ == "__main__":
    unittest.main()
