"""Tests for coherent phasor array gain, ULA Dirichlet pattern, spatial Nyquist, and matched filter."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.phasor_array import (
    coherent_array_snr,
    grating_lobe_alias_pair,
    matched_filter_snr,
    ula_array_factor_sq,
)


class PhasorArrayTests(unittest.TestCase):
    def test_coherent_snr_and_ula_dirichlet_identity(self) -> None:
        self.assertEqual(coherent_array_snr(8, Fraction(3), Fraction(2)), Fraction(36))
        for m in (2, 4, 7):
            self.assertAlmostEqual(ula_array_factor_sq(m, 0.0), float(m * m), places=12)
            self.assertAlmostEqual(ula_array_factor_sq(m, 2.0 * math.pi / m), 0.0, places=12)
            for psi in (0.3, 1.1, 2.5):
                lhs = (math.sin(psi / 2.0) ** 2) * ula_array_factor_sq(m, psi)
                rhs = math.sin(m * psi / 2.0) ** 2
                self.assertAlmostEqual(lhs, rhs, places=12)

    def test_grating_lobe_nyquist_and_matched_filter(self) -> None:
        s1, s2 = grating_lobe_alias_pair(Fraction(3, 4), Fraction(1))
        self.assertEqual(s1, Fraction(2, 3))
        self.assertEqual(s2, Fraction(-2, 3))
        # Exact phase difference = 2 * pi * (3/4) * (4/3) = 2 * pi
        self.assertEqual(Fraction(3, 4) * (s1 - s2), Fraction(1))

        a = [Fraction(1), Fraction(2), Fraction(-2)]
        opt_snr = matched_filter_snr(a, a)
        self.assertEqual(opt_snr, Fraction(9))
        self.assertLessEqual(
            matched_filter_snr(a, [Fraction(1), Fraction(1), Fraction(1)]), opt_snr
        )

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            grating_lobe_alias_pair(Fraction(1, 2), Fraction(1))
        with self.assertRaises(ValueError):
            matched_filter_snr([Fraction(1)], [Fraction(0)])


if __name__ == "__main__":
    unittest.main()
