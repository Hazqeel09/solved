"""Tests for Nyquist aliasing, Poisson event-stream frequency CRLB, and Wald stopping bounds."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.event_spectral import (
    event_frequency_crlb,
    jitter_phasor_attenuation,
    max_jitter_for_attenuation,
    nyquist_folded_alias,
    poisson_kl_rate,
    wald_stopping_lower_bounds,
)


class EventSpectralTests(unittest.TestCase):
    def test_nyquist_aliasing_exact_collision(self) -> None:
        fs = Fraction(1000)
        f_true = Fraction(650)
        f_alias = nyquist_folded_alias(f_true, fs)
        self.assertEqual(f_alias, Fraction(350))
        for n in range(-10, 11):
            c1 = math.cos(2.0 * math.pi * float(f_true) * n / float(fs))
            c2 = math.cos(2.0 * math.pi * float(f_alias) * n / float(fs))
            self.assertAlmostEqual(c1, c2, places=12)

    def test_jitter_attenuation_and_crlb_scaling(self) -> None:
        f0 = 600.0
        delta = 0.05
        sigma_max = max_jitter_for_attenuation(f0, delta)
        self.assertAlmostEqual(jitter_phasor_attenuation(f0, sigma_max), 1.0 - delta, places=12)

        c_base = event_frequency_crlb(0.05, 1000.0, 0.0, f0, 1e-5)
        c_double_t = event_frequency_crlb(0.10, 1000.0, 0.0, f0, 1e-5)
        self.assertAlmostEqual(c_double_t, c_base / 8.0, places=15)

        c_clutter = event_frequency_crlb(0.05, 1000.0, 500.0, f0, 1e-5)
        self.assertAlmostEqual(c_clutter, 2.0 * c_base, places=15)

    def test_poisson_kl_clutter_degradation_and_wald_floor(self) -> None:
        self.assertAlmostEqual(poisson_kl_rate(500.0, 500.0), 0.0, places=15)
        d0 = poisson_kl_rate(800.0, 400.0)
        d_clut = poisson_kl_rate(800.0 + 200.0, 400.0 + 200.0)
        self.assertGreater(d0, d_clut)
        self.assertGreater(d_clut, 0.0)

        asymp, exact_lb = wald_stopping_lower_bounds(alpha=0.001, beta=0.05, d_kl=d_clut)
        self.assertGreater(exact_lb, asymp)
        self.assertGreater(exact_lb, 0.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            nyquist_folded_alias(Fraction(400), Fraction(1000))
        with self.assertRaises(ValueError):
            wald_stopping_lower_bounds(0.5, 0.5, 1.0)
        with self.assertRaises(ValueError):
            poisson_kl_rate(0.0, 1.0)


if __name__ == "__main__":
    unittest.main()
