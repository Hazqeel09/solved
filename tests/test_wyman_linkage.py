"""Exact rational and numerical unit tests for solved.wyman_linkage."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.wyman_linkage import (
    apparent_ka_ratio_exact,
    bind_poly_exact,
    cooperative_unbound_coeffs,
    enumerate_site_states_poly,
    independent_sites_poly,
    max_multisite_switch_at_retention,
    mean_protons_exact,
    min_sites_for_switch,
    optimal_single_site_switch,
    site_retention_exact,
    site_switch_exact,
    solubility_permeability_exact,
    switch_ratio_gap_cooperative,
)


class WymanLinkageTests(unittest.TestCase):
    def test_coupled_wyman_global_ceiling_exact(self) -> None:
        # Coupled 3-site polynomials: P_B(h) = 1 + 2h + h^2 + 0.1 h^3, P_U(h) = 1 + 3h + 5h^2 + 10h^3
        b = [Fraction(1), Fraction(2), Fraction(1), Fraction(1, 10)]
        u = [Fraction(1), Fraction(3), Fraction(5), Fraction(10)]
        h1, h2 = Fraction(1, 100), Fraction(1, 4)
        ratio = apparent_ka_ratio_exact(b, u, h1, h2)
        self.assertLessEqual(ratio, (h2 / h1) ** 3)
        # Proton uptake is strictly increasing in h
        self.assertLess(mean_protons_exact(u, h1), mean_protons_exact(u, h2))
        self.assertLessEqual(mean_protons_exact(u, h2), Fraction(3))

        # Exact saturation by pure monomials P_B = 1, P_U = h^3
        sat = apparent_ka_ratio_exact([1, 0, 0, 0], [0, 0, 0, 1], h1, h2)
        self.assertEqual(sat, (h2 / h1) ** 3)

    def test_single_site_optimal_pka_ceiling_and_remainder_exact(self) -> None:
        # Exact rational square-root case: h1 = 1, h2 = 16, rho = 9 => sqrt(h1)=1, sqrt(h2)=4, sqrt(rho)=3
        h1, h2, rho = Fraction(1), Fraction(16), Fraction(9)
        opt_exact = Fraction((1 + 3 * 4) ** 2, (4 + 3 * 1) ** 2)  # 169 / 49
        self.assertEqual(opt_exact, Fraction(169, 49))
        self.assertLess(opt_exact, h2 / h1)
        self.assertLess(opt_exact, rho)

        # Unique optimum at K_U = sqrt(h1 * h2 / rho) = 4 / 3
        k_opt = Fraction(4, 3)
        self.assertEqual(site_switch_exact(k_opt, rho * k_opt, h1, h2), opt_exact)
        for ku in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)):
            s_val = site_switch_exact(ku, rho * ku, h1, h2)
            self.assertLess(s_val, opt_exact)

        # Float audit at physiological pH 7.4 -> 6.0
        audit = optimal_single_site_switch(7.4, 6.0, 2.0)
        self.assertAlmostEqual(0.5 * (audit.optimal_pka_u + audit.optimal_pka_b), 6.7, places=12)
        expected_opt = ((1.0 + (10.0**3.4) ** 0.5) / ((10.0**1.4) ** 0.5 + 10.0)) ** 2
        self.assertAlmostEqual(audit.optimal_switch, expected_opt, places=12)
        self.assertLess(audit.optimal_switch, audit.window_ratio)
        self.assertLess(audit.optimal_switch, audit.delta_pka_ratio)

    def test_single_and_multisite_pareto_conservation_exact(self) -> None:
        h1, h2 = Fraction(1), Fraction(25)
        r = h2 / h1
        sites = [
            (Fraction(1, 2), Fraction(50)),
            (Fraction(2), Fraction(100)),
            (Fraction(5), Fraction(200)),
        ]
        s_tot = Fraction(1)
        r_tot = Fraction(1)
        for ku, kb in sites:
            s_i = site_switch_exact(ku, kb, h1, h2)
            r_i = site_retention_exact(ku, kb, h1)
            self.assertLessEqual(s_i + (r - 1) * r_i, r)
            s_tot *= s_i
            r_tot *= r_i
        k = len(sites)
        lhs = float(s_tot) ** (1.0 / k) + (float(r) - 1.0) * (float(r_tot) ** (1.0 / k))
        self.assertLessEqual(lhs, float(r) + 1e-12)

        # Check multi-site helper consistency
        self.assertEqual(min_sites_for_switch(100.0, 1.4), 2)
        self.assertEqual(min_sites_for_switch(1000.0, 1.4), 3)
        self.assertGreater(
            max_multisite_switch_at_retention(3, 1.4, 0.5),
            max_multisite_switch_at_retention(1, 1.4, 0.5) * 10.0,
        )

    def test_solubility_permeability_law_exact(self) -> None:
        k_a = Fraction(1, 10**6)
        s0 = Fraction(5, 100)
        h1, h2 = Fraction(1, 10**7), Fraction(1, 10**2)
        s1, f1, s_ratio, f_ratio = solubility_permeability_exact(k_a, s0, h1, h2)
        self.assertEqual((s1 / s0) * f1, Fraction(1))
        self.assertGreaterEqual(s_ratio, Fraction(1))
        self.assertLessEqual(s_ratio, h2 / h1)
        self.assertEqual(s_ratio * f_ratio, Fraction(1))

    def test_independent_sites_polynomial_matches_microstate_enumeration(self) -> None:
        """Oracle: brute-force sum over 2^k protonation microstates equals the expanded product."""
        rng = random.Random(20261206)
        for _ in range(25):
            k = rng.randint(1, 5)
            consts = [Fraction(rng.randint(1, 50), rng.randint(1, 50)) for _ in range(k)]
            h = Fraction(rng.randint(1, 30), rng.randint(1, 30))
            self.assertEqual(
                bind_poly_exact(independent_sites_poly(consts), h),
                enumerate_site_states_poly(consts, h),
            )

    def test_global_ceiling_holds_for_random_coupled_polynomials_exactly(self) -> None:
        rng = random.Random(7)
        for _ in range(200):
            k = rng.randint(1, 5)
            b = [Fraction(rng.randint(0, 9), rng.randint(1, 5)) for _ in range(k + 1)]
            u = [Fraction(rng.randint(0, 9), rng.randint(1, 5)) for _ in range(k + 1)]
            if not any(b) or not any(u):
                continue
            h1 = Fraction(rng.randint(1, 40), rng.randint(1, 40))
            h2 = h1 * (1 + Fraction(rng.randint(0, 30), rng.randint(1, 6)))
            ratio = apparent_ka_ratio_exact(b, u, h1, h2)
            r = h2 / h1
            self.assertLessEqual(ratio, r**k)
            self.assertGreaterEqual(ratio, r ** (-k))

    def test_global_ceiling_constant_cannot_be_lowered(self) -> None:
        """Supremum family P_B = 1, P_U = 1 + A h^k: gap = (r^k - 1) / (1 + A h1^k)."""
        for k in (1, 2, 3, 6):
            h1, h2 = Fraction(1, 10), Fraction(3, 5)
            r = h2 / h1
            for a in (Fraction(1, 3), Fraction(1), Fraction(10**3), Fraction(10**9)):
                gap = switch_ratio_gap_cooperative(k, a, h1, h2)
                self.assertEqual(gap, (r**k - 1) / (1 + a * h1**k))
                self.assertGreater(gap, 0)  # the bound is not attained when h1 < h2
            eps = Fraction(1, 10**6)
            a_lean = r**k / (eps * h1**k)  # the choice used in the Lean proof
            self.assertLess(switch_ratio_gap_cooperative(k, a_lean, h1, h2), eps)
        # degenerate window h1 == h2: ratio is 1 = r^k and the gap is 0
        self.assertEqual(switch_ratio_gap_cooperative(2, Fraction(5), Fraction(1), Fraction(1)), 0)
        self.assertEqual(cooperative_unbound_coeffs(2, 4), [1, 0, 4])

    def test_single_site_ceiling_against_grid_scan(self) -> None:
        """Oracle: dense exact grid over K_U never exceeds the closed-form optimum."""
        h1, h2, rho = Fraction(1), Fraction(16), Fraction(9)
        opt = Fraction(169, 49)
        best = max(
            site_switch_exact(Fraction(i, 60), rho * Fraction(i, 60), h1, h2) for i in range(1, 600)
        )
        self.assertLessEqual(best, opt)
        self.assertEqual(
            site_switch_exact(Fraction(4, 3), 12, h1, h2), opt
        )  # K_U = 4/3 is on the grid
        # rho = 1: no shift budget, so no switch at all
        self.assertEqual(site_switch_exact(Fraction(2), Fraction(2), h1, h2), 1)

    def test_pareto_deficit_identity_exact(self) -> None:
        rng = random.Random(11)
        for _ in range(100):
            ku = Fraction(rng.randint(1, 30), rng.randint(1, 10))
            kb = ku * Fraction(rng.randint(1, 20), rng.randint(1, 5))
            kb = max(kb, ku)
            h1 = Fraction(rng.randint(1, 30), rng.randint(1, 10))
            h2 = h1 * Fraction(rng.randint(1, 40), rng.randint(1, 5))
            if h2 < h1:
                h2 = h1
            r = h2 / h1
            u, v = h1 / ku, h1 / kb
            lhs = (r - (r - 1) * site_retention_exact(ku, kb, h1)) - site_switch_exact(
                ku, kb, h1, h2
            )
            self.assertEqual(lhs, r * (r - 1) * v * (u - v) / ((1 + u) * (1 + r * v)))
            self.assertGreaterEqual(lhs, 0)
        # deficit is zero when K_U == K_B (no switch, retention 1)
        self.assertEqual(site_switch_exact(3, 3, 1, 9) + 8 * site_retention_exact(3, 3, 1), 9)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            independent_sites_poly([0])
        with self.assertRaises(ValueError):
            cooperative_unbound_coeffs(0, 1)
        with self.assertRaises(ValueError):
            enumerate_site_states_poly([1], 0)
        with self.assertRaises(ValueError):
            optimal_single_site_switch(6.0, 7.4, 1.0)
        with self.assertRaises(ValueError):
            optimal_single_site_switch(7.4, 6.0, -0.5)
        with self.assertRaises(ValueError):
            max_multisite_switch_at_retention(0, 1.4, 0.5)
        with self.assertRaises(ValueError):
            site_retention_exact(0, 1, 1)


if __name__ == "__main__":
    unittest.main()
