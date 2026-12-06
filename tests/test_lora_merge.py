"""Tests for low-rank adapter compression, task-vector orthogonality, and sign-conflict loss."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.lora_merge import (
    diagonal_tail_floor,
    frobenius_sq_error,
    lora_compression_ratio,
    matmul,
    sign_conflict_energy_loss,
    svd_tail_envelope,
    task_vector_sum_decomp,
)


class LoRAMergeTests(unittest.TestCase):
    def test_lora_compression_and_task_vector_decomp(self) -> None:
        ratio, compressed = lora_compression_ratio(1024, 1024, 16)
        self.assertTrue(compressed)
        self.assertEqual(ratio, Fraction(1, 32))
        ratio_hi, compressed_hi = lora_compression_ratio(16, 16, 8)
        self.assertFalse(compressed_hi)
        self.assertEqual(ratio_hi, Fraction(1))

        # Orthogonal task vectors decouple with zero cross term
        tot, diag, cross = task_vector_sum_decomp(
            [
                [Fraction(3), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(4), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(12)],
            ]
        )
        self.assertEqual(cross, Fraction(0))
        self.assertEqual(tot, diag)
        self.assertEqual(tot, Fraction(169))

        # Non-orthogonal task vectors
        tot2, diag2, cross2 = task_vector_sum_decomp(
            [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)]]
        )
        self.assertEqual(tot2, diag2 + cross2)
        self.assertEqual(cross2, Fraction(10))

    def test_svd_tail_envelope_and_sign_conflict(self) -> None:
        svs = [Fraction(10), Fraction(5), Fraction(3), Fraction(2), Fraction(1)]
        lo, tail, hi = svd_tail_envelope(svs, rank=2)
        self.assertEqual(lo, Fraction(9))
        self.assertEqual(tail, Fraction(14))
        self.assertEqual(hi, Fraction(27))
        self.assertLessEqual(lo, tail)
        self.assertLessEqual(tail, hi)

        avg_mag, loss = sign_conflict_energy_loss(Fraction(5), Fraction(-3))
        self.assertEqual(avg_mag, Fraction(1))
        self.assertLess(avg_mag, max(abs(Fraction(5)), abs(Fraction(-3))))
        self.assertEqual(loss, Fraction(16))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            lora_compression_ratio(0, 10, 2)
        with self.assertRaises(ValueError):
            task_vector_sum_decomp([])
        with self.assertRaises(ValueError):
            svd_tail_envelope([Fraction(1), Fraction(2)], rank=0)
        with self.assertRaises(ValueError):
            svd_tail_envelope([Fraction(2), Fraction(1)], rank=2)
        with self.assertRaises(ValueError):
            sign_conflict_energy_loss(Fraction(2), Fraction(1))

    def test_compression_threshold_brute_force(self) -> None:
        # r(m+n) < mn  <=>  r < mn/(m+n), checked exactly over a grid including equality cases.
        for m in range(1, 9):
            for n in range(1, 9):
                for r in range(1, 10):
                    ratio, strict = lora_compression_ratio(m, n, r)
                    self.assertEqual(strict, Fraction(r) < Fraction(m * n, m + n))
                    self.assertEqual(ratio, r * (Fraction(1, m) + Fraction(1, n)))
        # equality boundary (4,4,2): r(m+n) = mn, not strictly compressed
        self.assertFalse(lora_compression_ratio(4, 4, 2)[1])

    def test_eckart_young_floor_for_lora_products(self) -> None:
        # A = diag(5, 3, 2): sigma = (5, 3, 2). Any B'A' with inner dimension r has error >= tail_r.
        a = [
            [Fraction(5), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(3), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(2)],
        ]
        diag = [Fraction(5), Fraction(3), Fraction(2)]
        rng = random.Random(13)
        for r in (0, 1, 2, 3):
            floor = diagonal_tail_floor(diag, r)
            for _ in range(300):
                bp = [[Fraction(rng.randint(-6, 6), 2) for _ in range(r)] for _ in range(3)]
                ap = [[Fraction(rng.randint(-6, 6), 2) for _ in range(3)] for _ in range(r)]
                prod = matmul(bp, ap) if r else [[Fraction(0)] * 3 for _ in range(3)]
                self.assertGreaterEqual(frobenius_sq_error(a, prod), floor)
        # attainment by the truncated SVD (keep the top-r diagonal entries)
        trunc = [
            [a[i][j] if (i == j and i < 2) else Fraction(0) for j in range(3)] for i in range(3)
        ]
        self.assertEqual(frobenius_sq_error(a, trunc), diagonal_tail_floor(diag, 2))
        self.assertEqual(diagonal_tail_floor(diag, 2), Fraction(4))

    def test_tail_envelope_attainment_and_edges(self) -> None:
        d, r = 6, 2
        ones = [Fraction(1)] * d
        lo, tail, hi = svd_tail_envelope(ones, r)
        self.assertEqual(tail, hi)  # upper end attained by constant sequence
        step = [Fraction(1) if i <= r else Fraction(0) for i in range(d)]
        lo, tail, hi = svd_tail_envelope(step, r)
        self.assertEqual(tail, lo)  # lower end attained
        lo, tail, hi = svd_tail_envelope([Fraction(0)] * 3, 1)
        self.assertEqual((lo, tail, hi), (0, 0, 0))
        lo, tail, hi = svd_tail_envelope([Fraction(2), Fraction(1)], 1)  # r = d - 1
        self.assertEqual((lo, tail, hi), (1, 1, 1))
        with self.assertRaises(ValueError):
            diagonal_tail_floor([Fraction(1), Fraction(2)], 0)
        with self.assertRaises(ValueError):
            matmul([[Fraction(1), Fraction(2)]], [[Fraction(1)]])

    def test_task_vector_random_identity(self) -> None:
        rng = random.Random(21)
        for _ in range(100):
            k, dim = rng.randint(1, 5), rng.randint(1, 4)
            vecs = [[Fraction(rng.randint(-4, 4)) for _ in range(dim)] for _ in range(k)]
            tot, diag, cross = task_vector_sum_decomp(vecs)
            self.assertEqual(tot, diag + cross)


if __name__ == "__main__":
    unittest.main()
