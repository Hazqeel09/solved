"""Tests for proper scoring rules, Brier calibration decomposition, clipping, ECE and temperature."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from mpmath import iv

from solved.mpmath_scope import iv_workprec
from solved.proper_scoring import (
    binary_cross_entropy,
    brier_calibration_decomp,
    brier_expected,
    ece_and_cal2,
    eps_clip_bounds,
    temperature_scale,
)


def _direct_binned_brier(
    bins: list[tuple[Fraction, list[int]]],
) -> Fraction:
    """Mean squared error over all rows of raw (prediction, outcomes) per bin, computed without
    the decomposition formula."""
    rows = [(p, y) for p, ys in bins for y in ys]
    total = sum(((p - y) ** 2 for p, y in rows), Fraction(0)) / len(rows)
    return total


class ProperScoringTests(unittest.TestCase):
    def test_brier_decomposition_against_row_level_score(self) -> None:
        rng = random.Random(11)
        for _ in range(40):
            bins = []
            for _b in range(rng.randint(1, 5)):
                p = Fraction(rng.randint(0, 10), 10)
                outcomes = [rng.randint(0, 1) for _ in range(rng.randint(1, 8))]
                bins.append((p, outcomes))
            total_rows = sum(len(ys) for _, ys in bins)
            weights = [Fraction(len(ys), total_rows) for _, ys in bins]
            rates = [Fraction(sum(ys), len(ys)) for _, ys in bins]
            preds = [p for p, _ in bins]
            tot, refine, calib = brier_calibration_decomp(weights, rates, preds)
            direct = _direct_binned_brier(bins)
            self.assertEqual(tot, direct)  # row-level mean squared error
            self.assertEqual(tot, refine + calib)
            self.assertGreaterEqual(calib, 0)
            # calibration term vanishes iff every positive-weight bin is calibrated
            self.assertEqual(calib == 0, all(p == q for p, q in zip(preds, rates, strict=True)))
        # single bin, perfectly calibrated
        self.assertEqual(
            brier_calibration_decomp([Fraction(1)], [Fraction(1, 3)], [Fraction(1, 3)])[2], 0
        )
        # zero-weight bins cannot create a calibration penalty
        _, _, cal = brier_calibration_decomp(
            [Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(0)], [Fraction(1, 2), Fraction(1)]
        )
        self.assertEqual(cal, 0)

    def test_brier_strict_propriety_on_grid(self) -> None:
        for q in (Fraction(0), Fraction(1, 7), Fraction(1, 2), Fraction(9, 10), Fraction(1)):
            at_q = brier_expected(q, q)
            for k in range(0, 101):
                p = Fraction(k, 100)
                if p != q:
                    self.assertGreater(brier_expected(q, p), at_q)

    @iv_workprec(100)
    def test_logloss_strict_propriety_interval_arithmetic(self) -> None:

        def h(q: Fraction, p: Fraction):
            qq = iv.mpf(q.numerator) / q.denominator
            pp = iv.mpf(p.numerator) / p.denominator
            return -(qq * iv.log(pp) + (1 - qq) * iv.log(1 - pp))

        for q in (Fraction(1, 100), Fraction(3, 10), Fraction(1, 2), Fraction(97, 100)):
            for k in range(1, 100):
                p = Fraction(k, 100)
                gap = h(q, p) - h(q, q)
                if p == q:
                    self.assertTrue(gap.a <= 0 <= gap.b)
                else:
                    self.assertGreater(gap.a, 0)  # strictly positive, rigorously
        # float sanity check
        self.assertLess(binary_cross_entropy(0.3, 0.3), binary_cross_entropy(0.3, 0.31))

    @iv_workprec(100)
    def test_eps_clip_bounds_interval_arithmetic(self) -> None:
        for eps in (Fraction(1, 10**6), Fraction(1, 1000), Fraction(1, 10), Fraction(49, 100)):
            e = iv.mpf(eps.numerator) / eps.denominator
            cap = iv.log(1 / e)
            for p in (eps, Fraction(1, 2), 1 - eps):  # clipped predictions incl. both endpoints
                pp = iv.mpf(p.numerator) / p.denominator
                self.assertLessEqual(
                    (-iv.log(pp)).a, cap.b
                )  # equality at p = eps: intervals overlap
                self.assertLessEqual((-iv.log(1 - pp)).a, cap.b)
            regret = -iv.log(1 - e)
            self.assertLessEqual(regret.b, (e / (1 - e)).a)
        c, r, u = eps_clip_bounds(1e-3)
        self.assertAlmostEqual(c, math.log(1000), places=12)  # float sanity
        self.assertLessEqual(r, u)

    def test_ece_sandwich_random_and_equality_cases(self) -> None:
        rng = random.Random(5)
        for _ in range(300):
            b = rng.randint(1, 7)
            raw = [rng.randint(0, 5) for _ in range(b)]
            if sum(raw) == 0:
                raw[0] = 1
            weights = [Fraction(x, sum(raw)) for x in raw]
            errors = [Fraction(rng.randint(0, 12), 12) for _ in range(b)]
            ece, cal2 = ece_and_cal2(weights, errors)
            self.assertLessEqual(ece * ece, cal2)
            self.assertLessEqual(cal2, ece)
        w = [Fraction(1, 3)] * 3
        e_const = ece_and_cal2(w, [Fraction(1, 4)] * 3)
        self.assertEqual(e_const[0] ** 2, e_const[1])  # constant errors: lower end attained
        e_01 = ece_and_cal2(w, [Fraction(0), Fraction(1), Fraction(1)])
        self.assertEqual(e_01[0], e_01[1])  # errors in {0, 1}: upper end attained
        # sandwich with errors |q - p| computed from rates and predictions
        wts = [Fraction(1, 2), Fraction(1, 2)]
        q, p = [Fraction(1, 5), Fraction(9, 10)], [Fraction(3, 10), Fraction(7, 10)]
        ece, cal2 = ece_and_cal2(wts, [abs(a - b) for a, b in zip(q, p, strict=True)])
        self.assertEqual(cal2, brier_calibration_decomp(wts, q, p)[2])
        self.assertLessEqual(ece * ece, cal2)

    def test_temperature_scaling_rank_invariance(self) -> None:
        rng = random.Random(9)
        for _ in range(100):
            z = [Fraction(rng.randint(-20, 20), rng.randint(1, 5)) for _ in range(6)]
            t = Fraction(rng.randint(1, 30), rng.randint(1, 10))
            s = temperature_scale(z, t)
            for i, j in itertools.combinations(range(6), 2):
                self.assertEqual(z[i] < z[j], s[i] < s[j])
                self.assertEqual(z[i] == z[j], s[i] == s[j])
                self.assertEqual(s[j] - s[i], (z[j] - z[i]) / t)
        # positivity matters: dividing by -1 reverses the order
        self.assertGreater(Fraction(1) / -1, Fraction(2) / -1)
        with self.assertRaises(ValueError):
            temperature_scale([Fraction(1)], Fraction(-1))
        with self.assertRaises(ValueError):
            temperature_scale([Fraction(1)], Fraction(0))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            brier_calibration_decomp([], [], [])
        with self.assertRaises(ValueError):
            brier_calibration_decomp([Fraction(-1)], [Fraction(1)], [Fraction(1)])
        with self.assertRaises(ValueError):
            binary_cross_entropy(0.0, 0.5)
        with self.assertRaises(ValueError):
            eps_clip_bounds(0.5)
        with self.assertRaises(ValueError):
            ece_and_cal2([Fraction(1, 2)], [Fraction(1, 2)])
        with self.assertRaises(ValueError):
            ece_and_cal2([Fraction(1)], [Fraction(3, 2)])
        with self.assertRaises(ValueError):
            brier_expected(Fraction(2), Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
