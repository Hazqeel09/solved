"""Unit tests for solved.optical_strobe."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.optical_strobe import (
    contrasts,
    gaussian_bloom_radius,
    max_exposure_for_blur,
    strobe_snr_gain,
)


class OpticalStrobeTests(unittest.TestCase):
    def test_bloom_strobe_contrast_and_blur(self) -> None:
        ip, ith, sig = 100.0, 1.0, 2.0
        rb = gaussian_bloom_radius(ip, ith, sig)
        self.assertAlmostEqual(ip * math.exp(-(rb * rb) / (2.0 * sig * sig)), ith, places=12)
        self.assertLess(ip * math.exp(-((rb + 0.1) ** 2) / (2.0 * sig * sig)), ith)

        self.assertAlmostEqual(strobe_snr_gain(0.04), 5.0, places=14)
        self.assertGreater(strobe_snr_gain(0.25), 1.0)

        w_dark, m_dark = contrasts(Fraction(5), Fraction(1))
        w_bright, m_bright = contrasts(Fraction(5), Fraction(4))
        self.assertGreater(w_dark, w_bright)
        self.assertGreater(m_dark, m_bright)

        t1 = max_exposure_for_blur(Fraction(100), Fraction(1, 2))
        t2 = max_exposure_for_blur(Fraction(200), Fraction(1, 2))
        self.assertEqual(t2, t1 / 2)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            gaussian_bloom_radius(1.0, 2.0, 1.0)
        with self.assertRaises(ValueError):
            strobe_snr_gain(1.0)
        with self.assertRaises(ValueError):
            contrasts(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            max_exposure_for_blur(Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
