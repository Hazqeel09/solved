"""Exact rational and numerical unit tests for solved.wyman_linkage."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.wyman_linkage import (
    apparent_ka_ratio_exact,
    max_multisite_switch_at_retention,
    mean_protons_exact,
    min_sites_for_switch,
    optimal_single_site_switch,
    site_retention_exact,
    site_switch_exact,
    solubility_permeability_exact,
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

    def test_input_validation(self) -> None:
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
