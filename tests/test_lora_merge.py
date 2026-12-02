"""Tests for low-rank adapter compression, task-vector orthogonality, and sign-conflict loss."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.lora_merge import (
    lora_compression_ratio,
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


if __name__ == "__main__":
    unittest.main()
