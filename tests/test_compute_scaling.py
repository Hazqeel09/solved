"""Tests for Amdahl's law, Roofline algebra, and successive-halving budgets (exact Fractions).

Oracles: a direct makespan simulation of a parallel job for Amdahl; randomised parameters for the
roofline ceiling; exact simulation of the halving schedule.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.compute_scaling import (
    amdahl_speedup_bounds_exact,
    amdahl_speedup_exact,
    roofline_latency_exact,
    roofline_throughput_ceiling_exact,
    successive_halving_total_exact,
)

F = Fraction


class ComputeScalingTests(unittest.TestCase):
    def test_amdahl_bounds_against_makespan_simulation(self) -> None:
        ops = 1200
        for p_num in range(0, 11):
            p = F(p_num, 10)
            if p == 1:
                continue
            for k in (1, 2, 3, 4, 6, 10, 60, 1200):
                # direct simulation: serial ops run on one core, parallel ops split over k cores
                serial = ops - int(p * ops)
                parallel = int(p * ops)
                makespan = F(serial) + F(parallel, k)
                s_sim = F(ops) / makespan
                s, factor, ceiling = amdahl_speedup_bounds_exact(p, k)
                self.assertEqual(s, s_sim)
                self.assertGreaterEqual(s, 1)
                self.assertLessEqual(s, factor)
                if p > 0:
                    self.assertLess(s, ceiling)
                else:
                    self.assertEqual(s, 1)
        # near p = 1 the speedup approaches the factor k
        s, factor, _ = amdahl_speedup_bounds_exact(F(999999, 1000000), 8)
        self.assertLessEqual(s, factor)
        self.assertGreater(s, 7)
        # monotone in k
        vals = [amdahl_speedup_exact(F(1, 2), k) for k in (1, 2, 4, 8, 16)]
        self.assertEqual(vals, sorted(vals))
        self.assertEqual(amdahl_speedup_exact(F(1, 2), 1), 1)

    def test_roofline_latency_ridge_point_and_throughput_ceiling(self) -> None:
        # Peak = 1000 GFLOP/s, BW = 100 GB/s => ridge intensity I* = 10 FLOP/byte
        t_mem, ridge, reg_mem = roofline_latency_exact(400, 100, 1000, 100)
        self.assertEqual(ridge, 10)
        self.assertEqual(reg_mem, "memory-bound")
        self.assertEqual(t_mem, 1)
        t_comp, _, reg_comp = roofline_latency_exact(5000, 100, 1000, 100)
        self.assertEqual(reg_comp, "compute-bound")
        self.assertEqual(t_comp, 5)
        # at the ridge point both regimes agree
        t_r, _, _ = roofline_latency_exact(1000, 100, 1000, 100)
        self.assertEqual(t_r, 1)
        rng = random.Random(5)
        for _ in range(200):
            f = F(rng.randint(1, 5000))
            b = F(rng.randint(1, 500))
            pk = F(rng.randint(1, 2000))
            bw = F(rng.randint(1, 300))
            t_min, _, _ = roofline_latency_exact(f, b, pk, bw)
            ceil = roofline_throughput_ceiling_exact(f, b, pk, bw)
            self.assertEqual(f / t_min, ceil)  # attained at T = T_min
            self.assertLess(f / (t_min * F(3, 2)), ceil)  # strictly below for slower runs
        # F = 0: zero throughput
        self.assertEqual(roofline_throughput_ceiling_exact(0, 5, 10, 10), 0)

    def test_successive_halving_total_and_tightness(self) -> None:
        total, counts = successive_halving_total_exact(16, 2, 5, F(10))
        self.assertEqual(counts, [16, 8, 4, 2, 1])
        self.assertEqual(total, 5 * 16 * 10)  # tight: eta^k | n0
        total3, counts3 = successive_halving_total_exact(81, 3, 4, F(1, 2))
        self.assertEqual(counts3, [81, 27, 9, 3])
        self.assertEqual(total3, 4 * 81 * F(1, 2))
        # non-divisible: slack, still bounded
        total_s, counts_s = successive_halving_total_exact(10, 3, 3, F(1))
        self.assertEqual(counts_s, [10, 3, 1])
        self.assertEqual(total_s, 10 + 9 + 9)
        self.assertLess(total_s, 3 * 10)
        rng = random.Random(9)
        for _ in range(100):
            n0, eta, r = rng.randint(1, 200), rng.randint(2, 5), rng.randint(1, 6)
            b0 = F(rng.randint(0, 9), rng.randint(1, 3))
            tot, _ = successive_halving_total_exact(n0, eta, r, b0)
            self.assertLessEqual(tot, r * n0 * b0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            amdahl_speedup_exact(1, 2)
        with self.assertRaises(ValueError):
            amdahl_speedup_exact(F(1, 2), F(1, 2))
        with self.assertRaises(ValueError):
            roofline_latency_exact(10, 0, 100, 10)
        with self.assertRaises(ValueError):
            roofline_throughput_ceiling_exact(10, 1, 0, 10)
        with self.assertRaises(ValueError):
            successive_halving_total_exact(0, 2, 3, 1)
        with self.assertRaises(ValueError):
            successive_halving_total_exact(4, 1, 3, 1)
        with self.assertRaises(ValueError):
            successive_halving_total_exact(4, 2, 3, -1)


if __name__ == "__main__":
    unittest.main()
