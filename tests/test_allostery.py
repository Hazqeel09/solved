"""Exact unit tests for allosteric cooperativity and coupling barriers (Entry 16)."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import sympy

from solved.allostery import (
    cascade_budget_bounds,
    cascade_shift_exact,
    chain_end_shift_enumerated,
    eam_shift_exact,
    eam_states_enumerated,
    knf2_extremum_rational,
    knf2_hill_exact,
    link_shift_ceiling_rational,
    mwc_hill_ceiling_rational,
    mwc_hill_exact,
)


class AllosteryTests(unittest.TestCase):
    def test_mwc_hill_ceiling_and_unique_attainment(self) -> None:
        # Rational square c = 1/9 (sqrt_c = 1/3), n = 4 (tetramer)
        sqrt_c = Fraction(1, 3)
        c = sqrt_c**2
        n = 4
        ceiling = mwc_hill_ceiling_rational(n, sqrt_c)
        # 1 + 3 * ((2/3)/(4/3))^2 = 1 + 3/4 = 7/4
        self.assertEqual(ceiling, Fraction(7, 4))

        # Unique global maximizer: x* = 1/sqrt_c = 3, L* = (1/sqrt_c)^4 = 81
        x_opt = 1 / sqrt_c
        L_opt = x_opt**n
        opt = mwc_hill_exact(n, L_opt, c, x_opt)
        self.assertEqual(opt.hill_slope, ceiling)
        self.assertEqual(opt.r_state, Fraction(1, 2))
        self.assertEqual(opt.t_state, Fraction(1, 2))

        # Off-optimum parameters strictly below ceiling and strictly in (1, n)
        for L_val in [Fraction(1), Fraction(20), Fraction(81), Fraction(500)]:
            for x_val in [Fraction(1, 2), Fraction(2), Fraction(3), Fraction(10)]:
                res = mwc_hill_exact(n, L_val, c, x_val)
                self.assertGreater(res.hill_slope, 1)
                self.assertLess(res.hill_slope, n)
                if (L_val, x_val) == (L_opt, x_opt):
                    self.assertEqual(res.hill_slope, ceiling)
                else:
                    self.assertLess(res.hill_slope, ceiling)

        # Degenerate c = 1 gives Hill slope identically 1
        deg = mwc_hill_exact(4, Fraction(17), Fraction(1), Fraction(5, 2))
        self.assertEqual(deg.hill_slope, Fraction(1))

    def test_knf_negative_cooperativity_separates_from_mwc(self) -> None:
        # Anticooperative omega = 1/9 (sqrt_omega = 1/3) -> minimum Hill slope 1/2 < 1
        sqrt_w = Fraction(1, 3)
        w = sqrt_w**2
        ext = knf2_extremum_rational(sqrt_w)
        self.assertEqual(ext, Fraction(1, 2))
        self.assertEqual(knf2_hill_exact(w, 1 / sqrt_w), ext)

        for x_val in [Fraction(1, 5), Fraction(1), Fraction(3), Fraction(12)]:
            nh = knf2_hill_exact(w, x_val)
            self.assertGreaterEqual(nh, ext)
            self.assertLess(nh, 1)

        # Cooperative omega = 9 (sqrt_omega = 3) -> maximum Hill slope 3/2 > 1
        sqrt_w_pos = Fraction(3)
        w_pos = sqrt_w_pos**2
        ext_pos = knf2_extremum_rational(sqrt_w_pos)
        self.assertEqual(ext_pos, Fraction(3, 2))
        self.assertEqual(knf2_hill_exact(w_pos, 1 / sqrt_w_pos), ext_pos)
        for x_val in [Fraction(1, 10), Fraction(1, 3), Fraction(1), Fraction(4)]:
            nh = knf2_hill_exact(w_pos, x_val)
            self.assertGreater(nh, 1)
            self.assertLessEqual(nh, ext_pos)

    def test_eam_factorization_and_quarter_tanh_ceiling(self) -> None:
        # gamma = 9 (sqrt_gamma = 3) -> tanh(ln(9)/4) = (3 - 1)/(3 + 1) = 1/2
        sqrt_g = Fraction(3)
        g = sqrt_g**2
        ceil = link_shift_ceiling_rational(sqrt_g)
        self.assertEqual(ceil, Fraction(1, 2))
        self.assertAlmostEqual(float(ceil), math.tanh(math.log(9.0) / 4.0), places=15)

        # Exact attainment at K_B* = 1/sqrt_g = 1/3
        res_opt = eam_shift_exact(Fraction(1, 4), Fraction(1, 3), g, Fraction(100))
        self.assertEqual(res_opt.delta_pb, (res_opt.pa_alpha - res_opt.pa_0) * res_opt.link_shift)
        self.assertEqual(abs(res_opt.link_shift), ceil)
        self.assertLessEqual(abs(res_opt.delta_pb), ceil)

        # Off-poising strictly below ceiling
        res_off = eam_shift_exact(Fraction(2), Fraction(2), g, Fraction(10))
        self.assertEqual(res_off.delta_pb, (res_off.pa_alpha - res_off.pa_0) * res_off.link_shift)
        self.assertLess(abs(res_off.link_shift), ceil)

    def test_cascade_attenuation_and_uniform_budget_optimality(self) -> None:
        # 3-link exact rational chain with sqrt_gammas = [2, 3, 1/2]
        sqrt_gs = [Fraction(2), Fraction(3), Fraction(1, 2)]
        gs = [s**2 for s in sqrt_gs]
        opt_ks = [1 / s for s in sqrt_gs]
        ceil_prod = Fraction(1)
        for s in sqrt_gs:
            ceil_prod *= link_shift_ceiling_rational(s)
        # (1/3) * (1/2) * (1/3) = 1/18
        self.assertEqual(ceil_prod, Fraction(1, 18))
        self.assertEqual(abs(cascade_shift_exact(opt_ks, gs)), ceil_prod)

        # Suboptimal K values strictly attenuate further
        sub_ks = [Fraction(1), Fraction(1), Fraction(1)]
        self.assertLess(abs(cascade_shift_exact(sub_ks, gs)), ceil_prod)

        # Uniform budget strictly dominates non-uniform coupling allocation
        non_unif, unif = cascade_budget_bounds([0.5, 2.0, 6.5])
        self.assertLess(non_unif, unif)
        eq_non_unif, eq_unif = cascade_budget_bounds([3.0, 3.0, 3.0])
        self.assertAlmostEqual(eq_non_unif, eq_unif, places=15)

    def test_mwc_hill_slope_matches_symbolic_derivative(self) -> None:
        """Oracle: n_H = x Y' / (Y (1 - Y)) from the saturation function, via sympy."""
        x = sympy.symbols("x", positive=True)
        for n, lv, cv in (
            (1, 7, sympy.Rational(1, 3)),
            (2, 5, sympy.Rational(1, 9)),
            (4, 81, sympy.Rational(1, 9)),
            (3, sympy.Rational(1, 2), 4),
        ):
            num = x * (1 + x) ** (n - 1) + lv * cv * x * (1 + cv * x) ** (n - 1)
            z = (1 + x) ** n + lv * (1 + cv * x) ** n
            y = num / z
            nh = sympy.simplify(x * sympy.diff(y, x) / (y * (1 - y)))
            for xv in (Fraction(1, 7), Fraction(1), Fraction(3), Fraction(25)):
                exact = mwc_hill_exact(
                    n,
                    Fraction(int(sympy.numer(lv)), int(sympy.denom(lv))),
                    Fraction(int(sympy.numer(cv)), int(sympy.denom(cv))),
                    xv,
                ).hill_slope
                sym = nh.subs(x, sympy.Rational(xv.numerator, xv.denominator))
                self.assertEqual(
                    sympy.Rational(exact.numerator, exact.denominator), sympy.nsimplify(sym)
                )

    def test_mwc_ceiling_never_exceeded_on_grid_and_n1_degenerate(self) -> None:
        for sqrt_c in (Fraction(1, 2), Fraction(1, 3), Fraction(3), Fraction(2, 5)):
            c = sqrt_c**2
            for n in (1, 2, 5):
                ceil = mwc_hill_ceiling_rational(n, sqrt_c)
                for lv in (Fraction(1, 100), Fraction(1), Fraction(10), Fraction(10**4)):
                    for xv in (
                        Fraction(1, 50),
                        Fraction(1, 2),
                        Fraction(1),
                        Fraction(5),
                        Fraction(50),
                    ):
                        nh = mwc_hill_exact(n, lv, c, xv).hill_slope
                        self.assertLessEqual(nh, ceil)
                        self.assertGreaterEqual(nh, 1)
                if n == 1:
                    self.assertEqual(ceil, 1)

    def test_knf_hill_slope_matches_symbolic_derivative(self) -> None:
        x = sympy.symbols("x", positive=True)
        for om in (sympy.Rational(1, 9), sympy.Integer(1), sympy.Integer(9)):
            y = (x + om * x**2) / (1 + 2 * x + om * x**2)
            nh = sympy.simplify(x * sympy.diff(y, x) / (y * (1 - y)))
            for xv in (Fraction(1, 5), Fraction(2), Fraction(7)):
                got = knf2_hill_exact(Fraction(int(om.p), int(om.q)), xv)
                self.assertEqual(
                    sympy.Rational(got.numerator, got.denominator),
                    sympy.nsimplify(nh.subs(x, sympy.Rational(xv.numerator, xv.denominator))),
                )

    def test_eam_and_cascade_against_state_enumeration(self) -> None:
        rng = random.Random(41)
        for _ in range(60):
            ka, kb, g = (Fraction(rng.randint(1, 20), rng.randint(1, 9)) for _ in range(3))
            a = Fraction(rng.randint(0, 30), rng.randint(1, 5))
            res = eam_shift_exact(ka, kb, g, a)
            pa, pb = eam_states_enumerated(ka, kb, g, a)
            self.assertEqual((pa, pb), (res.pa_alpha, res.pb_alpha))
            pa0, pb0 = eam_states_enumerated(ka, kb, g, Fraction(0))
            self.assertEqual(pb - pb0, (pa - pa0) * res.link_shift)
        for m in range(0, 6):
            ks = [Fraction(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(m)]
            gs = [Fraction(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(m)]
            self.assertEqual(chain_end_shift_enumerated(ks, gs), cascade_shift_exact(ks, gs))

    def test_uniform_allocation_is_unique_maximizer_on_grid(self) -> None:
        """Brute force over integer allocations with fixed sum: only the uniform one attains the bound."""
        total = 12.0
        m = 3
        bound = math.tanh(total / m) ** m
        best_other = 0.0
        for i in range(1, 12):
            for j in range(1, 12):
                k = 12 - i - j
                if k < 1:
                    continue
                prod = math.tanh(i) * math.tanh(j) * math.tanh(k)
                if (i, j, k) == (4, 4, 4):
                    self.assertAlmostEqual(prod, bound, places=14)
                else:
                    best_other = max(best_other, prod)
                    self.assertLess(prod, bound)
        self.assertLess(best_other, bound)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            chain_end_shift_enumerated([Fraction(1)], [])
        with self.assertRaises(ValueError):
            eam_states_enumerated(Fraction(1), Fraction(0), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            mwc_hill_exact(0, Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            knf2_hill_exact(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            eam_shift_exact(Fraction(1), Fraction(1), Fraction(1), Fraction(-1))
        with self.assertRaises(ValueError):
            cascade_shift_exact([Fraction(1)], [Fraction(1), Fraction(2)])
        with self.assertRaises(ValueError):
            cascade_budget_bounds([])
        with self.assertRaises(ValueError):
            cascade_budget_bounds([1.0, 0.0])


if __name__ == "__main__":
    unittest.main()
