"""Unit tests for solved.optical_strobe."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.optical_strobe import (
    contrasts,
    gaussian_bloom_radius,
    linear_snr_squared,
    matched_filter_snr_squared,
    max_exposure_for_blur,
    strobe_best_snr_squared,
    strobe_snr_gain,
    strobe_vs_cw_ratio,
)

F = Fraction


class ElementaryTests(unittest.TestCase):
    def test_bloom_strobe_contrast_and_blur(self) -> None:
        ip, ith, sig = 100.0, 1.0, 2.0
        rb = gaussian_bloom_radius(ip, ith, sig)
        self.assertAlmostEqual(ip * math.exp(-(rb * rb) / (2.0 * sig * sig)), ith, places=12)
        self.assertLess(ip * math.exp(-((rb + 0.1) ** 2) / (2.0 * sig * sig)), ith)
        self.assertAlmostEqual(strobe_snr_gain(0.04), 5.0, places=14)
        w_dark, m_dark = contrasts(F(5), F(1))
        w_bright, m_bright = contrasts(F(5), F(4))
        self.assertGreater(w_dark, w_bright)
        self.assertGreater(m_dark, m_bright)
        self.assertEqual(
            max_exposure_for_blur(F(200), F(1, 2)), max_exposure_for_blur(F(100), F(1, 2)) / 2
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            gaussian_bloom_radius(1.0, 2.0, 1.0)
        with self.assertRaises(ValueError):
            strobe_snr_gain(1.0)
        with self.assertRaises(ValueError):
            contrasts(F(0), F(1))
        with self.assertRaises(ValueError):
            max_exposure_for_blur(F(0), F(1))


class MatchedFilterTests(unittest.TestCase):
    def test_exhaustive_grid_never_beats_bound_and_gate_attains(self) -> None:
        # Independent oracle: enumerate all integer weight vectors in {-2..2}^n.
        n, m, a, b = 4, 2, F(3), F(5, 2)
        signal = [a if i < m else F(0) for i in range(n)]
        var = [b] * n
        best = strobe_best_snr_squared(m, a, b)
        self.assertEqual(best, matched_filter_snr_squared(signal, var))
        seen_max = F(0)
        for w in itertools.product(range(-2, 3), repeat=n):
            if not any(w):
                continue
            val = linear_snr_squared([F(x) for x in w], signal, var)
            self.assertLessEqual(val, best)
            seen_max = max(seen_max, val)
        self.assertEqual(seen_max, best)
        # attained by the gate indicator, and strictly beaten by the ungated detector
        gate = [F(1) if i < m else F(0) for i in range(n)]
        self.assertEqual(linear_snr_squared(gate, signal, var), best)
        self.assertLess(linear_snr_squared([F(1)] * n, signal, var), best)

    def test_random_property_and_matched_weights(self) -> None:
        rng = random.Random(7)
        for _ in range(200):
            n = rng.randint(1, 6)
            s = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n)]
            v = [F(rng.randint(1, 6), rng.randint(1, 3)) for _ in range(n)]
            w = [F(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n)]
            bound = matched_filter_snr_squared(s, v)
            if any(w):
                self.assertLessEqual(linear_snr_squared(w, s, v), bound)
            if any(s):
                matched = [si / vi for si, vi in zip(s, v, strict=True)]
                self.assertEqual(linear_snr_squared(matched, s, v), bound)

    def test_strobe_vs_cw_ratio_from_first_principles(self) -> None:
        b = F(3)
        for n, m in [(4, 1), (6, 2), (10, 5), (7, 7)]:
            a = F(2)
            energy = m * a
            pulsed = matched_filter_snr_squared([a] * m + [F(0)] * (n - m), [b] * n)
            cw = matched_filter_snr_squared([energy / n] * n, [b] * n)
            self.assertEqual(pulsed / cw, strobe_vs_cw_ratio(n, m))
            self.assertEqual(pulsed / cw, F(n, m))
        self.assertEqual(strobe_vs_cw_ratio(5, 5), 1)  # duty cycle 1: no gain
        with self.assertRaises(ValueError):
            strobe_vs_cw_ratio(3, 4)

    def test_edge_cases(self) -> None:
        with self.assertRaises(ValueError):
            linear_snr_squared([F(0)], [F(1)], [F(1)])
        with self.assertRaises(ValueError):
            linear_snr_squared([F(1)], [F(1)], [F(0)])
        with self.assertRaises(ValueError):
            matched_filter_snr_squared([], [])
        with self.assertRaises(ValueError):
            strobe_best_snr_squared(0, F(1), F(1))
        self.assertEqual(matched_filter_snr_squared([F(0), F(0)], [F(1), F(1)]), 0)


if __name__ == "__main__":
    unittest.main()
