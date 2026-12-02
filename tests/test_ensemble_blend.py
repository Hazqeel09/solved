"""Tests for Krogh-Vedelsby ambiguity, equicorrelated floors, probability blends, and extrapolation."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.ensemble_blend import (
    equicorrelated_ensemble_variance,
    extrapolative_variance_factor,
    krogh_vedelsby_decomp,
    optimal_two_uncorr_blend,
    prob_blend_log_gain,
)


class EnsembleBlendTests(unittest.TestCase):
    def test_krogh_vedelsby_and_equicorrelated_floor(self) -> None:
        w = [Fraction(1, 2), Fraction(1, 2)]
        ens, avg, amb = krogh_vedelsby_decomp(w, [Fraction(2), Fraction(6)], Fraction(3))
        self.assertEqual(ens, avg - amb)
        self.assertEqual(ens, Fraction(1))
        self.assertEqual(avg, Fraction(5))
        self.assertEqual(amb, Fraction(4))

        v4, floor = equicorrelated_ensemble_variance(4, Fraction(8), Fraction(1, 4))
        self.assertEqual(floor, Fraction(2))
        self.assertEqual(v4, Fraction(7, 2))
        self.assertGreater(v4, floor)

    def test_weak_uncorr_prob_blend_and_negative_weights(self) -> None:
        # Even a 100x noisier uncorrelated predictor strictly improves the blend!
        w2, v_opt = optimal_two_uncorr_blend(Fraction(1), Fraction(100))
        self.assertEqual(w2, Fraction(1, 101))
        self.assertEqual(v_opt, Fraction(100, 101))
        self.assertLess(v_opt, Fraction(1))

        self.assertGreater(prob_blend_log_gain(0.2, 0.8), 0.0)
        self.assertEqual(prob_blend_log_gain(0.5, 0.5), 0.0)

        self.assertEqual(extrapolative_variance_factor(Fraction(1, 2)), Fraction(5, 2))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            krogh_vedelsby_decomp([Fraction(1, 2)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            equicorrelated_ensemble_variance(0, Fraction(1), Fraction(1, 2))
        with self.assertRaises(ValueError):
            optimal_two_uncorr_blend(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            prob_blend_log_gain(0.0, 0.5)
        with self.assertRaises(ValueError):
            extrapolative_variance_factor(Fraction(0))


if __name__ == "__main__":
    unittest.main()
