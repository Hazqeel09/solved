"""Tests for Krogh-Vedelsby ambiguity, equicorrelated floors, probability blends, extrapolation."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from solved.ensemble_blend import (
    certified_prob_blend_gain_positive,
    covariance_blend_variance,
    equicorrelated_covariance,
    equicorrelated_ensemble_variance,
    extrapolative_variance_factor,
    krogh_vedelsby_decomp,
    optimal_two_uncorr_blend,
    prob_blend_log_gain,
)


def _enumerated_blend_mse(weights, scales, shared_scale):
    """E[(sum_i w_i e_i)^2] by enumerating Rademacher outcomes.

    Noise e_i = shared_scale * Z + scales[i] * X_i with Z, X_i independent uniform on {-1, +1}.
    """
    n = len(weights)
    total = Fraction(0)
    outcomes = list(itertools.product((-1, 1), repeat=n + 1))
    for z, *xs in outcomes:
        err = sum(
            (w * (shared_scale * z + s * x) for w, s, x in zip(weights, scales, xs, strict=True)),
            Fraction(0),
        )
        total += err * err
    return total / len(outcomes)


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

    def test_krogh_vedelsby_random_and_degenerate(self) -> None:
        rng = random.Random(2026)
        for _ in range(100):
            m = rng.randint(1, 6)
            raw = [rng.randint(0, 5) for _ in range(m)]
            if sum(raw) == 0:
                raw[0] = 1
            w = [Fraction(x, sum(raw)) for x in raw]
            f = [Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(m)]
            y = Fraction(rng.randint(-9, 9), 3)
            ens, avg, amb = krogh_vedelsby_decomp(w, f, y)
            self.assertEqual(ens, avg - amb)
            self.assertLessEqual(ens, avg)
            self.assertGreaterEqual(amb, 0)
        # identical predictors: zero ambiguity, ensemble error equals average error
        ens, avg, amb = krogh_vedelsby_decomp([Fraction(1, 3)] * 3, [Fraction(2)] * 3, Fraction(0))
        self.assertEqual((ens, avg, amb), (Fraction(4), Fraction(4), Fraction(0)))
        # the identity needs only sum w = 1: a signed weight vector satisfies it, but then the
        # ambiguity can be negative and ens <= avg can fail
        ens, avg, amb = krogh_vedelsby_decomp(
            [Fraction(3, 2), Fraction(-1, 2)], [Fraction(1), Fraction(2)], Fraction(0)
        )
        self.assertEqual(ens, avg - amb)
        self.assertLess(amb, 0)
        self.assertGreater(ens, avg)
        with self.assertRaises(ValueError):
            krogh_vedelsby_decomp([Fraction(1, 2), Fraction(1, 3)], [Fraction(1)] * 2, Fraction(0))

    def test_equicorrelated_variance_from_covariance_and_enumeration(self) -> None:
        rng = random.Random(8)
        for m in range(1, 5):
            for _ in range(10):
                a = Fraction(rng.randint(0, 4), rng.randint(1, 3))  # shared-noise scale
                b = Fraction(rng.randint(1, 4), rng.randint(1, 3))  # idiosyncratic scale
                sigma2 = a * a + b * b
                rho = a * a / sigma2
                w = [Fraction(1, m)] * m
                direct = _enumerated_blend_mse(w, [b] * m, a)  # enumerates the actual noise law
                via_cov = covariance_blend_variance(w, equicorrelated_covariance(m, sigma2, rho))
                closed, floor = equicorrelated_ensemble_variance(m, sigma2, rho)
                self.assertEqual(direct, via_cov)
                self.assertEqual(direct, closed)
                self.assertGreaterEqual(closed, floor)
                if rho < 1:
                    self.assertGreater(closed, floor)
        # boundary rho = 1 gives sigma2 for every M; rho = 0 gives sigma2 / M
        self.assertEqual(equicorrelated_ensemble_variance(7, Fraction(3), Fraction(1))[0], 3)
        self.assertEqual(
            equicorrelated_ensemble_variance(6, Fraction(3), Fraction(0))[0], Fraction(1, 2)
        )

    def test_variance_monotone_in_m(self) -> None:
        prev = None
        for m in range(1, 30):
            v, _ = equicorrelated_ensemble_variance(m, Fraction(5), Fraction(1, 5))
            if prev is not None:
                self.assertLessEqual(v, prev)
            prev = v

    def test_weak_uncorr_blend_by_enumeration_and_grid_minimum(self) -> None:
        # Even a 100x noisier uncorrelated predictor strictly improves the blend!
        w2, v_opt = optimal_two_uncorr_blend(Fraction(1), Fraction(100))
        self.assertEqual(w2, Fraction(1, 101))
        self.assertEqual(v_opt, Fraction(100, 101))
        self.assertLess(v_opt, Fraction(1))
        # Rademacher noises with scales s1, s2 have variances s1^2, s2^2; enumerate the blend.
        for s1, s2 in (
            (Fraction(1), Fraction(10)),
            (Fraction(2), Fraction(3)),
            (Fraction(1), Fraction(1)),
        ):
            v1, v2 = s1 * s1, s2 * s2
            t, vmin = optimal_two_uncorr_blend(v1, v2)
            self.assertEqual(_enumerated_blend_mse([1 - t, t], [s1, s2], Fraction(0)), vmin)
            # unique minimizer: every other weight on a rational grid is strictly worse
            for k in range(-20, 41):
                w = Fraction(k, 20)
                mse = _enumerated_blend_mse([1 - w, w], [s1, s2], Fraction(0))
                self.assertGreaterEqual(mse, vmin)
                self.assertEqual(mse == vmin, w == t)

    def test_prob_blend_and_extrapolation(self) -> None:
        self.assertGreater(prob_blend_log_gain(0.2, 0.8), 0.0)
        # float sanity check only (not a certificate); the certified path is below
        self.assertAlmostEqual(prob_blend_log_gain(0.5, 0.5), 0.0, places=12)
        self.assertTrue(certified_prob_blend_gain_positive(Fraction(1, 5), Fraction(4, 5)))
        self.assertTrue(certified_prob_blend_gain_positive(Fraction(1, 1000), Fraction(999, 1000)))
        self.assertFalse(certified_prob_blend_gain_positive(Fraction(1, 2), Fraction(1, 2)))

        self.assertEqual(extrapolative_variance_factor(Fraction(1, 2)), Fraction(5, 2))
        # enumerate the extrapolating blend of two independent unit-variance Rademacher noises
        alpha = Fraction(3, 2)
        mse = _enumerated_blend_mse([1 + alpha, -alpha], [Fraction(1), Fraction(1)], Fraction(0))
        self.assertEqual(mse, extrapolative_variance_factor(alpha))
        self.assertGreater(mse, 1)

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
        with self.assertRaises(ValueError):
            covariance_blend_variance([Fraction(1)], [[Fraction(1), Fraction(0)]])
        with self.assertRaises(ValueError):
            certified_prob_blend_gain_positive(Fraction(0), Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
