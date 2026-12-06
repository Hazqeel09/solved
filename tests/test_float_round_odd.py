"""Tests for solved.float_round_odd.

Independent oracles: exhaustive enumeration of every number of small binary formats (the
membership test ``is_float`` is cross-checked against enumeration), and rounding functions
defined from the sorted list of format numbers and their two neighbours (not from the floor
formulas used by the scaled Lean-mirroring functions).
"""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from solved.float_round_odd import (
    argmax_margin_preserved,
    cancellation_condition_number,
    double_round_scaled,
    float_values,
    is_float,
    round_ne_scaled,
    round_nearest_even,
    round_odd_scaled,
    round_to_nearest_grid,
    round_to_odd,
    significand,
    sterbenz_difference,
)

F = Fraction


class FormatTests(unittest.TestCase):
    def test_is_float_matches_enumeration(self) -> None:
        for p, emin, emax in ((2, -2, 3), (3, 0, 4), (4, -3, 2)):
            window = float_values(p, emin, emax)
            members = set(window)
            top = window[-1]
            step = F(2) ** (emin - 2)
            x = F(0)
            while x <= top:
                # every format number <= top = (2^p - 1) 2^emax lies in the enumerated window
                self.assertEqual(is_float(x, p, emin), x in members, (p, emin, x))
                self.assertEqual(is_float(-x, p, emin), x in members)
                x += step

    def test_is_float_rejects(self) -> None:
        self.assertFalse(is_float(F(1, 3), 4, -5))
        self.assertFalse(is_float(F(5), 2, 0))  # 5 needs three bits
        self.assertTrue(is_float(F(6), 2, 0))  # 3 * 2
        self.assertFalse(is_float(F(1, 4), 3, -1))  # exponent below emin
        self.assertTrue(is_float(F(1, 2), 3, -1))
        self.assertTrue(is_float(F(0), 2, 0))
        with self.assertRaises(ValueError):
            is_float(F(1), 1, 0)

    def test_significand_parity_alternates(self) -> None:
        # consecutive positive format numbers (also across binade and subnormal boundaries)
        # have significands of opposite parity: this is what makes round-to-odd well defined
        for p, emin in ((2, -1), (3, -2), (4, 0)):
            vals = [v for v in float_values(p, emin, emin + 5) if v > 0]
            sigs = [significand(v, p, emin) for v in vals]
            for s1, s2 in zip(sigs, sigs[1:]):
                self.assertNotEqual(s1 % 2, s2 % 2)
        with self.assertRaises(ValueError):
            significand(F(0), 3, -2)


class SterbenzTests(unittest.TestCase):
    def test_exhaustive_small_formats(self) -> None:
        checked = 0
        for p, emin in ((2, -1), (3, -2), (4, -2)):
            window = float_values(p, emin, emin + 5)
            signed = sorted(set(window) | {-v for v in window})
            for x, y in itertools.product(signed, repeat=2):
                if y / 2 <= x <= 2 * y:
                    self.assertTrue(is_float(x - y, p, emin), (p, emin, x, y))
                    self.assertEqual(sterbenz_difference(x, y, p, emin), x - y)
                    checked += 1
        self.assertGreater(checked, 1000)

    def test_hypothesis_is_needed(self) -> None:
        # 6 - 1 = 5 is not a (p=2, emin=0) number although 6 and 1 are (matches the Lean example)
        p, emin = 2, 0
        self.assertTrue(is_float(F(6), p, emin) and is_float(F(1), p, emin))
        self.assertFalse(is_float(F(5), p, emin))
        with self.assertRaises(ValueError):
            sterbenz_difference(F(6), F(1), p, emin)
        # outside-hypothesis failures exist in every small format
        for p, emin in ((2, 0), (3, -1), (4, -2)):
            window = float_values(p, emin, emin + 5)
            bad = [
                (x, y)
                for x, y in itertools.product(window, repeat=2)
                if y > 0 and not (y / 2 <= x <= 2 * y) and not is_float(x - y, p, emin)
            ]
            self.assertTrue(bad)

    def test_boundary_factors(self) -> None:
        p, emin = 3, -3
        y = F(3, 4)
        self.assertEqual(sterbenz_difference(2 * y, y, p, emin), y)  # x = 2y
        self.assertEqual(sterbenz_difference(y / 2, y, p, emin), -y / 2)  # x = y/2
        self.assertEqual(sterbenz_difference(y, y, p, emin), 0)
        with self.assertRaises(ValueError):
            sterbenz_difference(F(1, 3), y, p, emin)  # not a format number


class DoubleRoundingTests(unittest.TestCase):
    def test_scaled_functions_match_enumeration_oracle(self) -> None:
        # Within one binade with unit u the format numbers are the integer multiples of u.
        p, emin = 3, -2
        values = float_values(p, emin, emin + 6)
        e = 1  # binade [2, 4): u = 2**(e-p+1) = 1/2
        u = F(2) ** (e - p + 1)
        x = F(2)
        while x < 4:
            rn = round_nearest_even(x, values, p, emin)
            self.assertEqual(F(round_ne_scaled(x / u)) * u, rn)
            x += F(1, 64)

    def test_round_to_odd_basic(self) -> None:
        p, emin = 3, -2
        values = float_values(p, emin, emin + 6)
        for x in (F(0), F(2), F(5, 2), F(21, 8), F(1, 100), F(39, 4)):
            r = round_to_odd(x, values, p, emin)
            if is_float(x, p, emin):
                self.assertEqual(r, x)
            else:
                self.assertEqual(significand(r, p, emin) % 2, 1)
        self.assertEqual(round_odd_scaled(F(5, 2)), 3)
        self.assertEqual(round_odd_scaled(F(7, 2)), 3)
        self.assertEqual(round_odd_scaled(F(4)), 4)
        self.assertEqual(round_ne_scaled(F(5, 2)), 2)
        self.assertEqual(round_ne_scaled(F(7, 2)), 4)
        self.assertEqual(round_ne_scaled(F(-5, 2)), -2)

    def test_double_rounding_exhaustive_grids(self) -> None:
        """RN_p(RO_q(x)) = RN_p(x) for q >= p + 2, at every x on a grid finer than the q-format,
        over the whole range (subnormal, normal, binade boundaries)."""
        for p, k, emin in ((3, 2, -2), (3, 3, -2), (4, 2, -1), (2, 2, -1), (2, 4, 0)):
            q = p + k
            emin_q = emin - k
            emax = emin + 3
            vals_p = float_values(p, emin, emax)
            vals_q = float_values(q, emin_q, emax)
            top = vals_p[-1]
            step = F(2) ** (emin_q - 3)
            x = F(0)
            count = 0
            while x <= top:
                lhs = round_nearest_even(round_to_odd(x, vals_q, q, emin_q), vals_p, p, emin)
                rhs = round_nearest_even(x, vals_p, p, emin)
                self.assertEqual(lhs, rhs, (p, k, x))
                x += step
                count += 1
            self.assertGreater(count, 500)

    def test_one_extra_bit_is_not_enough(self) -> None:
        """k = 1 fails (the Lean counterexample t = 5/8 in coarse units, and in an enumerated
        format)."""
        self.assertNotEqual(double_round_scaled(F(5, 8), 1), round_ne_scaled(F(5, 8)))
        self.assertEqual(double_round_scaled(F(5, 8), 2), round_ne_scaled(F(5, 8)))
        p, emin, k = 3, -2, 1
        q, emin_q = p + k, emin - k
        vals_p = float_values(p, emin, emin + 3)
        vals_q = float_values(q, emin_q, emin + 3)
        bad = []
        x = F(0)
        while x <= vals_p[-1]:
            lhs = round_nearest_even(round_to_odd(x, vals_q, q, emin_q), vals_p, p, emin)
            if lhs != round_nearest_even(x, vals_p, p, emin):
                bad.append(x)
            x += F(2) ** (emin_q - 2)
        self.assertTrue(bad)

    def test_scaled_double_rounding_property(self) -> None:
        rng = random.Random(99)
        for _ in range(3000):
            j = rng.randint(2, 6)
            t = F(rng.randint(-5000, 5000), rng.choice((1, 3, 7, 64, 1000, 4096)))
            self.assertEqual(double_round_scaled(t, j), round_ne_scaled(t), (t, j))
        # exact ties and near-ties on the coarse grid
        for j in (2, 3):
            for n in range(-6, 7):
                for off in (F(-1, 2**j + 1), F(0), F(1, 2**j + 1), F(1, 10**6)):
                    t = F(2 * n + 1, 2) + off
                    self.assertEqual(double_round_scaled(t, j), round_ne_scaled(t))
        with self.assertRaises(ValueError):
            double_round_scaled(F(1), -1)

    def test_enumeration_rejects_out_of_range(self) -> None:
        vals = float_values(3, -2, 0)
        with self.assertRaises(ValueError):
            round_nearest_even(vals[-1] + 1, vals, 3, -2)
        with self.assertRaises(ValueError):
            round_to_odd(F(-1), vals, 3, -2)
        with self.assertRaises(ValueError):
            float_values(3, 0, -1)


class ElementaryTests(unittest.TestCase):
    def test_nearest_half_up(self) -> None:
        u = F(1, 8)
        rng = random.Random(3)
        for _ in range(300):
            x = F(rng.randint(-1000, 1000), rng.randint(1, 50))
            k, res = round_to_nearest_grid(x, u)
            self.assertLessEqual(abs(res), u / 2)
            self.assertEqual(res, x - k * u)
        k, res = round_to_nearest_grid(F(1, 16), u)  # exact tie rounds up
        self.assertEqual((k, res), (1, F(-1, 16)))
        with self.assertRaises(ValueError):
            round_to_nearest_grid(F(1), F(0))

    def test_argmax_margin(self) -> None:
        scores = [F(5), F(3), F(1)]
        delta = F(9, 10)
        self.assertTrue(argmax_margin_preserved(scores, [F(51, 10), F(21, 10), F(3, 2)], delta))
        # margin exactly 2*delta can flip to a tie: the strict hypothesis gap > 2*delta matters
        self.assertFalse(argmax_margin_preserved([F(2), F(0)], [F(1), F(1)], F(1)))
        with self.assertRaises(ValueError):
            argmax_margin_preserved(scores, [F(5)], delta)
        with self.assertRaises(ValueError):
            argmax_margin_preserved(scores, [F(9), F(3), F(1)], delta)

    def test_cancellation(self) -> None:
        self.assertEqual(cancellation_condition_number(F(1), F(2)), F(1))
        k = cancellation_condition_number(F(1), F(-999, 1000))
        self.assertEqual(k, F(1999, 1000) / F(1, 1000))
        eps = F(1, 1000)
        x, y = F(1), F(-999, 1000)
        self.assertLessEqual(abs(x + y), eps * (abs(x) + abs(y)))
        self.assertGreaterEqual(k, 1 / eps)
        with self.assertRaises(ValueError):
            cancellation_condition_number(F(1), F(-1))


if __name__ == "__main__":
    unittest.main()
