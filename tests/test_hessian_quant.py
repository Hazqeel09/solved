"""Tests for Hessian-weighted quantization bounds, two-variable compensation, bit allocation.

Oracles: exhaustive search over integer bit allocations (exact Fractions) for the bit-allocation
lower bound and its attainment, a rational grid scan for the two-variable minimizer, and seeded
random instances.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.hessian_quant import (
    bit_floor_power,
    bit_loss_integer,
    brute_force_integer_allocation,
    diagonal_rounding_loss_and_bound,
    gptq_two_var_compensation,
    group_quant_mse_comparison,
    outlier_step_ratio,
    real_optimal_allocation,
    two_variable_loss,
)


class DiagonalBoundTests(unittest.TestCase):
    def test_bound_random_and_tight_at_half_step(self) -> None:
        rng = random.Random(1)
        for _ in range(50):
            n = rng.randint(1, 5)
            h = [Fraction(rng.randint(0, 9), rng.randint(1, 3)) for _ in range(n)]
            s = [Fraction(rng.randint(0, 9), rng.randint(1, 3)) for _ in range(n)]
            e = [s_i / 2 * Fraction(rng.randint(-4, 4), 4) for s_i in s]
            loss, bound = diagonal_rounding_loss_and_bound(h, e, s)
            self.assertLessEqual(loss, bound)
            # worst case |e| = s/2 attains the bound
            loss_w, bound_w = diagonal_rounding_loss_and_bound(h, [x / 2 for x in s], s)
            self.assertEqual(loss_w, bound_w)
            # halving steps divides the bound by 4
            _, bound_half = diagonal_rounding_loss_and_bound(
                h, [Fraction(0)] * n, [x / 2 for x in s]
            )
            self.assertEqual(bound_half * 4, bound)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            diagonal_rounding_loss_and_bound(
                [Fraction(1)], [Fraction(1)], [Fraction(1)]
            )  # |e| > s/2
        with self.assertRaises(ValueError):
            diagonal_rounding_loss_and_bound([Fraction(-1)], [Fraction(0)], [Fraction(1)])
        with self.assertRaises(ValueError):
            diagonal_rounding_loss_and_bound([], [], [])
        with self.assertRaises(ValueError):
            diagonal_rounding_loss_and_bound(
                [Fraction(1)], [Fraction(0)], [Fraction(1), Fraction(1)]
            )


class TwoVariableTests(unittest.TestCase):
    def test_minimizer_by_grid_scan_and_schur_value(self) -> None:
        h11, h12, h22, d1 = Fraction(4), Fraction(2), Fraction(5), Fraction(1)
        d2, q_min, q0 = gptq_two_var_compensation(h11, h12, h22, d1)
        self.assertEqual(d2, Fraction(-2, 5))
        self.assertEqual((q_min, q0), (Fraction(8, 5), Fraction(2)))
        self.assertEqual(two_variable_loss(h11, h12, h22, d1, d2), q_min)
        for k in range(-40, 41):
            t = Fraction(k, 10)
            q = two_variable_loss(h11, h12, h22, d1, t)
            self.assertGreaterEqual(q, q_min)
            if q == q_min:
                self.assertEqual(t, d2)

    def test_random_pd_instances_and_no_gain_cases(self) -> None:
        rng = random.Random(4)
        for _ in range(40):
            h22 = Fraction(rng.randint(1, 9))
            h12 = Fraction(rng.randint(-5, 5))
            h11 = h12 * h12 / h22 + Fraction(rng.randint(1, 9))
            d1 = Fraction(rng.randint(-5, 5))
            d2, q_min, q0 = gptq_two_var_compensation(h11, h12, h22, d1)
            self.assertLessEqual(q_min, q0)
            self.assertEqual(q_min < q0, h12 * d1 != 0)
            self.assertEqual(two_variable_loss(h11, h12, h22, d1, d2), q_min)
            self.assertGreaterEqual(q_min, 0)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            gptq_two_var_compensation(Fraction(1), Fraction(2), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            gptq_two_var_compensation(
                Fraction(1), Fraction(1), Fraction(1), Fraction(1)
            )  # singular
        with self.assertRaises(ValueError):
            gptq_two_var_compensation(Fraction(1), Fraction(0), Fraction(0), Fraction(1))


class BitAllocationTests(unittest.TestCase):
    def test_lower_bound_holds_for_every_integer_allocation(self) -> None:
        rng = random.Random(8)
        for _ in range(12):
            d = rng.randint(2, 3)
            h = [Fraction(rng.randint(1, 20), rng.randint(1, 3)) for _ in range(d)]
            total = rng.randint(0, 6)
            floor_pow = bit_floor_power(h, total)
            best, bits = brute_force_integer_allocation(h, total, -4, 8)
            self.assertEqual(sum(bits), total)
            # (loss)^d >= floor^d, compared exactly
            self.assertGreaterEqual(best**d, floor_pow)

    def test_attained_when_optimum_is_integral(self) -> None:
        # h_i = c 4^{k_i}: optimum b_i = B/d + k_i - mean(k) is integral for the choices below
        c = Fraction(3, 2)
        ks, total = (2, 0, 1), 6  # mean k = 1, B/d = 2: b* = (3, 1, 2)
        h = [c * Fraction(4) ** k for k in ks]
        best, bits = brute_force_integer_allocation(h, total, -2, 8)
        self.assertEqual(bits, (3, 1, 2))
        self.assertEqual(best**3, bit_floor_power(h, total))
        # all layer distortions are equal at the optimum
        terms = {x * Fraction(4) ** (-b) for x, b in zip(h, bits, strict=True)}
        self.assertEqual(len(terms), 1)

    def test_not_attained_when_integer_constraint_binds(self) -> None:
        h = [Fraction(1), Fraction(1)]
        best, bits = brute_force_integer_allocation(h, 1, -3, 4)  # B/d = 1/2, no integer optimum
        self.assertGreater(best**2, bit_floor_power(h, 1))
        self.assertIn(bits, [(0, 1), (1, 0)])

    def test_real_optimum_float_sanity(self) -> None:
        h = [1.0, 4.0, 16.0]
        b = real_optimal_allocation(h, 6.0)
        self.assertAlmostEqual(sum(b), 6.0, places=12)
        terms = [x * 4.0 ** (-bi) for x, bi in zip(h, b, strict=True)]
        self.assertAlmostEqual(max(terms), min(terms), places=12)
        bound = 3 * math.prod(h) ** (1 / 3) * 4.0 ** (-6.0 / 3)
        self.assertAlmostEqual(sum(terms), bound, places=12)
        # perturbing the allocation increases the loss
        b2 = [b[0] + 0.1, b[1] - 0.1, b[2]]
        self.assertGreater(sum(x * 4.0 ** (-bi) for x, bi in zip(h, b2, strict=True)), sum(terms))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            bit_loss_integer([Fraction(0)], [1])
        with self.assertRaises(ValueError):
            bit_loss_integer([Fraction(1)], [1, 2])
        with self.assertRaises(ValueError):
            bit_floor_power([], 0)
        with self.assertRaises(ValueError):
            brute_force_integer_allocation([Fraction(1)], 100, 0, 3)
        with self.assertRaises(ValueError):
            brute_force_integer_allocation([Fraction(1)], 0, 3, 0)
        with self.assertRaises(ValueError):
            real_optimal_allocation([1.0, -1.0], 2.0)


class ScalingTests(unittest.TestCase):
    def test_outlier_ratio(self) -> None:
        self.assertEqual(outlier_step_ratio(Fraction(8), Fraction(2)), 4)
        with self.assertRaises(ValueError):
            outlier_step_ratio(Fraction(2), Fraction(2))
        with self.assertRaises(ValueError):
            outlier_step_ratio(Fraction(2), Fraction(0))

    def test_group_bound(self) -> None:
        g, glob = group_quant_mse_comparison(
            [Fraction(128), Fraction(128)], [Fraction(1), Fraction(8)], Fraction(7)
        )
        self.assertLess(g, glob)
        # equal maxima: no gain (equality)
        g2, glob2 = group_quant_mse_comparison(
            [Fraction(3), Fraction(5)], [Fraction(2), Fraction(2)], Fraction(1)
        )
        self.assertEqual(g2, glob2)
        # zero-weight group with smaller max: no strict gain
        g3, glob3 = group_quant_mse_comparison(
            [Fraction(0), Fraction(5)], [Fraction(1), Fraction(2)], Fraction(1)
        )
        self.assertEqual(g3, glob3)
        with self.assertRaises(ValueError):
            group_quant_mse_comparison([Fraction(1)], [Fraction(1)], Fraction(0))
        with self.assertRaises(ValueError):
            group_quant_mse_comparison([Fraction(-1)], [Fraction(1)], Fraction(1))


if __name__ == "__main__":
    unittest.main()
