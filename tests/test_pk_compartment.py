"""Tests for one-compartment IV-bolus repeated dosing.

Independent oracles: superposition of decaying boluses (mpmath, a different derivation from the
recursion), scanning admissible doses with exact Fractions, sympy symbolic integration, and
mpmath numerical quadrature for the AUC.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

import mpmath
import sympy

from solved.pk_compartment import (
    admissible_dose_bounds,
    average_concentration,
    closed_form_peak,
    half_life_fraction,
    loading_dose,
    max_interval,
    post_dose_peaks,
    steady_state_auc,
    steady_state_peak_trough,
)


class AccumulationTests(unittest.TestCase):
    def test_recursion_equals_closed_form_and_is_below_css(self) -> None:
        rng = random.Random(5)
        for _ in range(50):
            r = Fraction(rng.randint(1, 19), 20)
            dose = Fraction(rng.randint(1, 50), rng.randint(1, 4))
            vol = Fraction(rng.randint(1, 30), rng.randint(1, 3))
            n = rng.randint(0, 15)
            peaks = post_dose_peaks(dose, vol, r, n)
            c_ss, trough = steady_state_peak_trough(dose, vol, r)
            for j, p in enumerate(peaks, start=1):
                self.assertEqual(p, closed_form_peak(dose, vol, r, j))
                self.assertLess(p, c_ss)
            self.assertEqual(c_ss / trough, 1 / r)
            self.assertEqual(c_ss * r + dose / vol, c_ss)  # fixed point

    @mpmath.workdps(40)
    def test_superposition_oracle_with_real_exponentials(self) -> None:
        dose, vol, k, tau = mpmath.mpf(100), mpmath.mpf(10), mpmath.mpf("0.1"), mpmath.mpf(8)
        r = mpmath.exp(-k * tau)
        for n in (1, 2, 5, 12):
            # concentration just after the n-th bolus by superposition of n decaying boluses
            t = (n - 1) * tau
            sup = sum((dose / vol) * mpmath.exp(-k * (t - i * tau)) for i in range(n))
            closed = (dose / vol) * (1 - r**n) / (1 - r)
            self.assertLess(abs(sup - closed), mpmath.mpf(10) ** -30)  # sanity, not a certificate

    def test_loading_dose_reaches_css_immediately(self) -> None:
        r = Fraction(3, 5)
        dose, vol = Fraction(100), Fraction(10)
        d_l = loading_dose(dose, r)
        c_ss, _ = steady_state_peak_trough(dose, vol, r)
        self.assertEqual(d_l / vol, c_ss)
        # first dose D_L then maintenance doses D: peak stays at C_ss
        p = d_l / vol
        for _ in range(6):
            p = p * r + dose / vol
            self.assertEqual(p, c_ss)

    def test_edge_cases(self) -> None:
        self.assertEqual(post_dose_peaks(Fraction(1), Fraction(1), Fraction(1, 2), 0), [])
        self.assertEqual(
            post_dose_peaks(Fraction(1), Fraction(1), Fraction(1, 2), 1), [Fraction(1)]
        )
        # r near 1: huge accumulation factor
        c_ss, _ = steady_state_peak_trough(Fraction(1), Fraction(1), Fraction(999, 1000))
        self.assertEqual(c_ss, Fraction(1000))

    def test_validation(self) -> None:
        for bad_r in (Fraction(0), Fraction(1), Fraction(3, 2), Fraction(-1, 2)):
            with self.assertRaises(ValueError):
                closed_form_peak(Fraction(1), Fraction(1), bad_r, 1)
        with self.assertRaises(ValueError):
            post_dose_peaks(Fraction(0), Fraction(1), Fraction(1, 2), 1)
        with self.assertRaises(ValueError):
            post_dose_peaks(Fraction(1), Fraction(1), Fraction(1, 2), -1)
        with self.assertRaises(ValueError):
            loading_dose(Fraction(-1), Fraction(1, 2))


class AdmissibleDoseTests(unittest.TestCase):
    def test_scan_matches_interval(self) -> None:
        rng = random.Random(9)
        for _ in range(30):
            r = Fraction(rng.randint(1, 19), 20)
            c_eff = Fraction(rng.randint(1, 5))
            c_tox = c_eff + Fraction(rng.randint(1, 10))
            vol = Fraction(rng.randint(1, 5))
            lo, hi = admissible_dose_bounds(c_eff, c_tox, vol, r)
            for step in range(0, 80):
                d = Fraction(step, 4)
                if d <= 0:
                    continue
                c_ss = d / vol / (1 - r)
                ok = c_ss * r >= c_eff and c_ss <= c_tox
                self.assertEqual(ok, lo <= d <= hi)
            self.assertEqual(lo <= hi, r >= c_eff / c_tox)

    def test_boundary_single_dose(self) -> None:
        # r = C_eff / C_tox: window collapses to one dose
        c_eff, c_tox, vol = Fraction(2), Fraction(8), Fraction(5)
        lo, hi = admissible_dose_bounds(c_eff, c_tox, vol, c_eff / c_tox)
        self.assertEqual(lo, hi)
        # just below: empty
        lo2, hi2 = admissible_dose_bounds(c_eff, c_tox, vol, c_eff / c_tox - Fraction(1, 1000))
        self.assertGreater(lo2, hi2)

    @mpmath.workdps(30)
    def test_max_interval_and_validation(self) -> None:
        self.assertAlmostEqual(
            max_interval(2.0, 8.0, 0.1), float(mpmath.log(4) / mpmath.mpf("0.1")), places=10
        )
        # at tau = max_interval, r = C_eff / C_tox (float sanity check)
        tau = max_interval(2.0, 8.0, 0.1)
        self.assertAlmostEqual(mpmath.exp(-0.1 * tau), 0.25, places=12)
        with self.assertRaises(ValueError):
            max_interval(5.0, 5.0, 0.1)
        with self.assertRaises(ValueError):
            max_interval(1.0, 2.0, 0.0)
        with self.assertRaises(ValueError):
            admissible_dose_bounds(Fraction(2), Fraction(1), Fraction(1), Fraction(1, 2))


class HalfLifeAndAucTests(unittest.TestCase):
    @mpmath.workdps(40)
    def test_half_life_accumulation_via_mpmath(self) -> None:
        k = mpmath.mpf("0.37")
        t_half = mpmath.log(2) / k
        for m in range(0, 8):
            for n in (1, 2, 3, 5):
                tau = m * t_half / n  # then n * tau = m * t_half
                if tau == 0:
                    continue
                r = mpmath.exp(-k * tau)
                frac = 1 - r**n
                self.assertLess(
                    abs(
                        frac
                        - mpmath.mpf(half_life_fraction(m).numerator)
                        / half_life_fraction(m).denominator
                    ),
                    mpmath.mpf(10) ** -30,
                )
        self.assertEqual(half_life_fraction(5), Fraction(31, 32))
        self.assertEqual(half_life_fraction(0), 0)
        with self.assertRaises(ValueError):
            half_life_fraction(-1)

    @mpmath.workdps(30)
    def test_auc_symbolic_and_numeric_and_tau_invariance(self) -> None:
        D, V, k, tau, t = sympy.symbols("D V k tau t", positive=True)
        r = sympy.exp(-k * tau)
        css = (D / V) / (1 - r)
        auc = sympy.integrate(css * sympy.exp(-k * t), (t, 0, tau), conds="none")
        self.assertEqual(sympy.simplify(auc - D / (k * V)), 0)
        for tau_v in (mpmath.mpf(1), mpmath.mpf(4), mpmath.mpf(24)):
            kk, dd, vv = mpmath.mpf("0.2"), mpmath.mpf(100), mpmath.mpf(10)
            css_v = dd / vv / (1 - mpmath.exp(-kk * tau_v))
            num = mpmath.quad(lambda x: css_v * mpmath.exp(-kk * x), [0, tau_v])
            self.assertLess(abs(num - dd / (kk * vv)), mpmath.mpf(10) ** -20)
        self.assertEqual(steady_state_auc(Fraction(100), Fraction(10), Fraction(1, 5)), 50)
        self.assertEqual(
            average_concentration(Fraction(100), Fraction(10), Fraction(1, 5), Fraction(4)),
            Fraction(25, 2),
        )
        self.assertEqual(
            average_concentration(Fraction(100), Fraction(10), Fraction(1, 5), Fraction(8)),
            Fraction(25, 4),
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            steady_state_auc(Fraction(1), Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            average_concentration(Fraction(1), Fraction(1), Fraction(1), Fraction(0))


if __name__ == "__main__":
    unittest.main()
