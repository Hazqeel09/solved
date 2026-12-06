"""Tests for coherent phasor array gain, ULA Dirichlet pattern, spatial Nyquist, and matched filter."""

from __future__ import annotations

import cmath
import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.mpmath_scope import iv_workdps
from solved.phasor_array import (
    alias_pairs_on_grid,
    coherent_array_snr,
    combiner_moments_by_enumeration,
    first_null_scan,
    grating_lobe_alias_pair,
    matched_filter_snr,
    ula_array_factor_sq,
)


class CoherentCombiningTests(unittest.TestCase):
    def test_snr_gain_by_exact_enumeration(self) -> None:
        # Independent oracle: enumerate all noise sign patterns (mean/variance of the real sum).
        for m in (1, 2, 5, 8):
            for amp, s in ((Fraction(3), Fraction(2)), (Fraction(-1, 2), Fraction(1, 3))):
                mean, var = combiner_moments_by_enumeration(m, amp, s)
                self.assertEqual(mean, m * amp)
                self.assertEqual(var, m * s * s)
                self.assertEqual(mean * mean / var, coherent_array_snr(m, amp, s * s))
                self.assertEqual(coherent_array_snr(m, amp, s * s), m * amp * amp / (s * s))

    def test_zero_signal_and_validation(self) -> None:
        self.assertEqual(coherent_array_snr(4, Fraction(0), Fraction(1)), Fraction(0))
        with self.assertRaises(ValueError):
            coherent_array_snr(0, Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            coherent_array_snr(2, Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            combiner_moments_by_enumeration(0, Fraction(1), Fraction(1))


class DirichletTests(unittest.TestCase):
    def test_pattern_against_complex_phasor_sum(self) -> None:
        # Float sanity check (not a certificate): compare with |sum exp(i m psi)|^2 and the closed form.
        rng = random.Random(7)
        for m in (1, 2, 3, 8, 13):
            for _ in range(20):
                psi = rng.uniform(-7.0, 7.0)
                direct = abs(sum(cmath.exp(1j * k * psi) for k in range(m))) ** 2
                self.assertAlmostEqual(ula_array_factor_sq(m, psi), direct, places=9)
                self.assertAlmostEqual(
                    math.sin(psi / 2) ** 2 * direct, math.sin(m * psi / 2) ** 2, places=9
                )
            self.assertAlmostEqual(ula_array_factor_sq(m, 0.0), m * m, places=9)

    def test_first_null_is_two_pi_over_m(self) -> None:
        for m in (2, 3, 4, 8):
            self.assertAlmostEqual(ula_array_factor_sq(m, 2 * math.pi / m), 0.0, places=9)
            # no earlier null on a fine grid (steps chosen so 2*pi/m is a grid point)
            steps = 120 * m
            scan = first_null_scan(m, steps)
            self.assertAlmostEqual(scan, 2 * math.pi / m, places=9)

    def test_single_element_and_validation(self) -> None:
        self.assertAlmostEqual(ula_array_factor_sq(1, 1.234), 1.0, places=12)
        with self.assertRaises(ValueError):
            ula_array_factor_sq(0, 0.1)
        with self.assertRaises(ValueError):
            first_null_scan(1)


class NyquistTests(unittest.TestCase):
    def test_brute_force_alias_pairs(self) -> None:
        for d in (Fraction(1, 4), Fraction(1, 2)):
            self.assertEqual(alias_pairs_on_grid(d, Fraction(1), 12), [])
        for d in (Fraction(3, 5), Fraction(3, 4), Fraction(1)):
            self.assertTrue(alias_pairs_on_grid(d, Fraction(1), 12))

    def test_explicit_witness(self) -> None:
        for d in (Fraction(3, 4), Fraction(51, 100), Fraction(2)):
            s1, s2 = grating_lobe_alias_pair(d, Fraction(1))
            self.assertTrue(-1 < s2 < s1 < 1)
            self.assertEqual(d * (s1 - s2), Fraction(1))
        with self.assertRaises(ValueError):
            grating_lobe_alias_pair(Fraction(1, 2), Fraction(1))  # boundary d = lambda/2
        with self.assertRaises(ValueError):
            grating_lobe_alias_pair(Fraction(0), Fraction(1))


class PhaseErrorTests(unittest.TestCase):
    @iv_workdps(30)
    def test_phase_error_floor_interval_arithmetic(self) -> None:
        # Interval enclosures (mpmath.iv): the bound must never be provably violated.
        rng = random.Random(17)
        for delta in (iv.mpf(0), iv.mpf("0.3"), iv.mpf(1), iv.pi / 2):
            m = 5
            floor = m * iv.cos(delta)
            poly = m * (1 - delta**2 / 2)
            self.assertGreaterEqual(floor.b, poly.a)  # M cos D >= M (1 - D^2/2)
            # extreme phases phi_m = +-Delta: equality in the first inequality
            total = sum(iv.cos(delta if k % 2 else -delta) for k in range(m))
            self.assertLessEqual(abs(total.mid - floor.mid), 1e-20)
            # random interior phases: sum cos >= M cos D
            phis = [delta * iv.mpf(rng.uniform(-1, 1)) for _ in range(m)]
            interior = sum(iv.cos(p) for p in phis)
            self.assertGreaterEqual(interior.b, floor.a)
        # Delta = pi/2: floor is 0 and every cos(phi) >= 0
        self.assertLessEqual(abs((5 * iv.cos(iv.pi / 2)).mid), 1e-20)
        self.assertLess((1 - (iv.pi / 2) ** 2 / 2).b, 0)


class MatchedFilterTests(unittest.TestCase):
    def test_optimality_random_and_attainment(self) -> None:
        rng = random.Random(11)
        for _ in range(200):
            m = rng.randint(1, 6)
            a = [Fraction(rng.randint(-5, 5)) for _ in range(m)]
            w = [Fraction(rng.randint(-5, 5)) for _ in range(m)]
            if all(x == 0 for x in w):
                continue
            self.assertLessEqual(matched_filter_snr(a, w), sum(x * x for x in a))
        a = [Fraction(1), Fraction(2), Fraction(-2)]
        self.assertEqual(matched_filter_snr(a, a), Fraction(9))
        # scaling invariance of the optimum and the equality case w = c a
        self.assertEqual(matched_filter_snr(a, [Fraction(5) * x for x in a]), Fraction(9))
        # orthogonal weights give zero
        self.assertEqual(
            matched_filter_snr([Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]), 0
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            matched_filter_snr([Fraction(1)], [Fraction(0)])
        with self.assertRaises(ValueError):
            matched_filter_snr([Fraction(1)], [Fraction(1), Fraction(2)])


if __name__ == "__main__":
    unittest.main()
