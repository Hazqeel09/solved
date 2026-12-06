"""Tests for the rounding models: a finite floating-point format, uniform grids, recurrences.

Oracle: an explicit enumeration of every number of a small format (``FPFormat.values``) and a
brute-force nearest-element search, with exact rational arithmetic throughout.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.precision_drift import (
    FPFormat,
    contractive_error_envelope,
    double_rounding_grid_witness,
    double_rounding_witness,
    fl_product,
    higham_gamma_bound,
    hybrid_trunk_diffusion_bound,
    nearest_grid_point,
    product_relative_error,
)

F = Fraction
FMT = FPFormat(beta=2, p=4, emin=-3, emax=5)
FMT3 = FPFormat(beta=2, p=3, emin=-3, emax=5)
FMT10 = FPFormat(beta=10, p=2, emin=-2, emax=3)


def _sample_normal(rng: random.Random, fmt: FPFormat, count: int) -> list[Fraction]:
    lo = Fraction(fmt.beta) ** (fmt.emin - 1)
    hi = Fraction(fmt.beta) ** (fmt.emax - 1)
    out: list[Fraction] = []
    while len(out) < count:
        x = Fraction(rng.randint(1, 10**6), 10**4)
        x = lo + (hi - lo) * x / 100 if x < 100 else x
        if fmt.in_normal(x):
            out.append(x if rng.random() < 0.5 else -x)
    return out


class FormatTests(unittest.TestCase):
    def test_enumeration_basic_facts(self) -> None:
        vals = FMT.values
        self.assertEqual(vals, tuple(sorted(vals)))
        self.assertIn(F(0), vals)
        self.assertEqual(vals[-1], (2**4 - 1) * F(2) ** (5 - 4))  # (beta^p - 1) beta^(emax-p)
        self.assertEqual(vals[0], -vals[-1])
        self.assertIn(F(1), vals)  # 1 = 8 * 2^(1-4)
        self.assertEqual(FMT.unit_roundoff, F(1, 16))
        self.assertEqual(FMT10.unit_roundoff, F(1, 20))

    def test_standard_model_for_every_nearest_choice(self) -> None:
        rng = random.Random(1)
        for fmt in (FMT, FMT3, FMT10):
            u = fmt.unit_roundoff
            for x in _sample_normal(rng, fmt, 120):
                for r in fmt.nearest(x):
                    self.assertLessEqual(abs(r - x), u * abs(x))

    def test_standard_model_bound_is_nearly_attained_on_a_scan(self) -> None:
        # not a sharpness claim: record how close the worst relative error gets to u
        u = FMT.unit_roundoff
        worst = F(0)
        x = F(1)
        while x < 2:
            worst = max(worst, abs(FMT.nearest(x)[0] - x) / x)
            x += F(1, 997)
        self.assertLessEqual(worst, u)
        self.assertGreater(worst, u * F(9, 10))

    def test_boundary_of_normal_range_and_ties(self) -> None:
        # exactly at the lower end of the normal range: representable power of the radix
        low = F(2) ** (FMT.emin - 1)
        self.assertTrue(FMT.in_normal(low))
        self.assertEqual(FMT.nearest(low), [low])
        # a tie between neighbours 1 and 1 + 2^(1-p): both are nearest
        tie = 1 + F(1, 16)
        self.assertEqual(FMT.nearest(tie), [F(1), F(1) + F(1, 8)])
        # outside the normal range the hypotheses of the theorems fail
        self.assertFalse(FMT.in_normal(F(2) ** (FMT.emax - 1)))
        self.assertFalse(FMT.in_normal(low / 2))


class StagnationTests(unittest.TestCase):
    def test_every_float_stagnates_below_threshold(self) -> None:
        # for w with beta^k <= |w| and |delta| < beta^(k-p)/2 every nearest point of w + delta is w
        fmt = FMT
        b = F(fmt.beta)
        for w in fmt.values:
            if w == 0:
                continue
            for k in range(fmt.emin - 1, fmt.emax + 1):
                if b**k > abs(w):
                    continue
                bound = b ** (k - fmt.p) / 2
                for num in (-99, -50, -1, 0, 1, 50, 99):
                    delta = bound * F(num, 100)
                    self.assertEqual(fmt.nearest(w + delta), [w], (w, k, delta))

    def test_threshold_cannot_be_raised_at_a_power_of_the_radix(self) -> None:
        # w = beta^k: predecessor is w - beta^(k-p); at delta = -beta^(k-p)/2 the tie includes it
        fmt = FMT
        b = F(fmt.beta)
        for k in range(fmt.emin, fmt.emax - 1):
            w = b**k
            step = b ** (k - fmt.p)
            near = fmt.nearest(w - step / 2)
            self.assertIn(w - step, near)
            self.assertIn(w, near)

    def test_uniform_grid_stagnation(self) -> None:
        spacing = F(1, 4)
        w = F(3, 4)
        for num in (-49, -1, 0, 1, 49):
            self.assertEqual(nearest_grid_point(w + spacing * F(num, 100), spacing), w)


class ProductErrorTests(unittest.TestCase):
    def test_floating_point_product_error_bound(self) -> None:
        rng = random.Random(2)
        fmt = FPFormat(beta=2, p=6, emin=-10, emax=12)
        u = fmt.unit_roundoff
        checked = 0
        for _ in range(60):
            n = rng.randint(1, 6)
            factors = [F(rng.randint(5, 40), rng.randint(5, 40)) for _ in range(n + 1)]
            for pick in (lambda c: c[0], lambda c: c[-1]):
                try:
                    partial = fl_product(fmt, factors, pick)
                except ValueError:
                    continue
                exact = F(1)
                for a in factors:
                    exact *= a
                gamma = higham_gamma_bound(n, u)
                self.assertLessEqual(abs(partial[-1] - exact), gamma * abs(exact))
                checked += 1
        self.assertGreater(checked, 80)

    def test_product_outside_normal_range_is_rejected(self) -> None:
        with self.assertRaises(ValueError):
            fl_product(FMT, [F(2) ** 4, F(2) ** 4])
        with self.assertRaises(ValueError):
            fl_product(FMT, [])

    def test_higham_gamma_with_random_deltas(self) -> None:
        rng = random.Random(3)
        u = F(1, 2**10)
        for _ in range(100):
            k = rng.randint(0, 12)
            deltas = [u * F(rng.randint(-100, 100), 100) for _ in range(k)]
            self.assertLessEqual(product_relative_error(deltas), higham_gamma_bound(k, u))

    def test_higham_gamma_is_attained_by_the_extremal_choice_only_in_the_limit(self) -> None:
        # delta_k = +u for all k gives (1+u)^k - 1 < k u / (1 - k u): the bound is not attained
        u = F(1, 100)
        for k in (1, 2, 5):
            self.assertLess(product_relative_error([u] * k), higham_gamma_bound(k, u))
        # k = 1: |delta| <= u gives error u, while the bound is u/(1-u) > u
        self.assertGreater(higham_gamma_bound(1, u), u)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            higham_gamma_bound(5, F(1, 5))
        with self.assertRaises(ValueError):
            higham_gamma_bound(-1, F(1, 5))
        with self.assertRaises(ValueError):
            FPFormat(beta=1, p=3, emin=0, emax=1)
        with self.assertRaises(ValueError):
            nearest_grid_point(F(1), F(0))


class DoubleRoundingTests(unittest.TestCase):
    def test_relative_bound_for_all_tie_choices(self) -> None:
        # F' has more precision than F; round to F' first, then to F
        rng = random.Random(5)
        fine = FMT
        coarse = FMT3
        u1, u2 = fine.unit_roundoff, coarse.unit_roundoff
        for x in _sample_normal(rng, fine, 150):
            for x1 in fine.nearest(x):
                if not coarse.in_normal(x1):
                    continue
                for x2 in coarse.nearest(x1):
                    self.assertLessEqual(abs(x2 - x), (u1 + u2 + u1 * u2) * abs(x))

    def test_double_rounding_can_differ_from_single_rounding(self) -> None:
        # a case where rounding via F' (p = 4) then F (p = 3) differs from direct rounding to F
        found = False
        x = F(1)
        while x < 2:
            direct = set(FMT3.nearest(x))
            two_step = {y for x1 in FMT.nearest(x) for y in FMT3.nearest(x1)}
            if not two_step <= direct:
                found = True
                break
            x += F(1, 4096)
        self.assertTrue(found)

    def test_grid_witness_with_genuine_nearest_steps(self) -> None:
        for m in (1, 2, 5):
            delta = F(1, 7)
            w = double_rounding_grid_witness(delta, m)
            fine_pts = [k * delta for k in range(-3, 2 * m + 4)]
            coarse_pts = [k * w["coarse"] for k in range(-3, 5)]
            dist = lambda pts, v: min(abs(v - q) for q in pts)  # noqa: E731
            self.assertEqual(abs(w["x"] - w["x1"]), dist(fine_pts, w["x"]))
            self.assertIn(w["x1"], fine_pts)
            self.assertEqual(abs(w["x1"] - w["x2"]), dist(coarse_pts, w["x1"]))
            self.assertIn(w["x2"], coarse_pts)
            self.assertEqual(abs(w["x2"] - w["x"]), (w["coarse"] + delta) / 2)
            # one rounding of x to the coarse grid has error at most coarse/2
            self.assertLessEqual(dist(coarse_pts, w["x"]), w["coarse"] / 2)
            self.assertGreater(abs(w["x2"] - w["x"]), w["coarse"] / 2)

    def test_abstract_witness_bounds(self) -> None:
        w = double_rounding_witness(F(1), F(1, 4))
        self.assertEqual(w["total_err"], F(5, 8))
        self.assertLessEqual(w["stage1_err"], F(1, 8))
        self.assertLessEqual(w["stage2_err"], F(1, 2))
        self.assertGreater(w["total_err"], w["single_bound"])
        with self.assertRaises(ValueError):
            double_rounding_witness(F(0), F(1))
        with self.assertRaises(ValueError):
            double_rounding_grid_witness(F(1), 0)


class RecurrenceTests(unittest.TestCase):
    def test_hybrid_bound_against_worst_case_recurrence(self) -> None:
        rng = random.Random(6)
        for _ in range(30):
            s = rng.randint(1, 6)
            lips = [F(rng.randint(0, 6), 3) for _ in range(s)]
            mags = [F(rng.randint(0, 5)) for _ in range(s)]
            eps1, u2 = F(rng.randint(0, 5), 7), F(rng.randint(0, 5), 11)
            e = eps1
            for L, M in zip(lips, mags, strict=True):
                e = L * e + u2 * M  # worst case of the recurrence
            self.assertEqual(hybrid_trunk_diffusion_bound(eps1, lips, u2, mags), e)

    def test_contractive_envelope_equals_iterated_worst_case(self) -> None:
        rho, eta, e0 = F(3, 5), F(1, 7), F(2)
        e = e0
        for steps in range(0, 9):
            bound, asympt = contractive_error_envelope(e0, rho, eta, steps)
            self.assertEqual(bound, e)
            self.assertLessEqual(bound, asympt)
            e = rho * e + eta
        self.assertEqual(contractive_error_envelope(F(0), F(0), F(1), 3)[0], F(1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            contractive_error_envelope(F(1), F(1), F(1), 2)
        with self.assertRaises(ValueError):
            contractive_error_envelope(F(1), F(1, 2), F(-1), 2)
        with self.assertRaises(ValueError):
            hybrid_trunk_diffusion_bound(F(1), [F(1)], F(1), [])


if __name__ == "__main__":
    unittest.main()
