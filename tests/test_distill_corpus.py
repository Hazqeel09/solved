"""Tests for knowledge-distillation risk decomposition, corpus floors, and retrieval fusion."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.distill_corpus import (
    cross_entropy_kl_decomp,
    finite_corpus_total_risk,
    retrieval_optimal_blend,
    temperature_scaled_gap,
)


class DistillCorpusTests(unittest.TestCase):
    def test_kd_kl_risk_decomposition(self) -> None:
        p = [0.6, 0.3, 0.1]
        qt = [0.5, 0.35, 0.15]
        qs = [0.4, 0.4, 0.2]
        res = cross_entropy_kl_decomp(p, qt, qs)
        self.assertAlmostEqual(res["H_student"], res["H_p"] + res["KL_student"], places=12)
        self.assertAlmostEqual(
            res["H_student"] - res["H_teacher"], res["KL_student"] - res["KL_teacher"], places=12
        )
        self.assertGreaterEqual(res["KL_student"], 0.0)

    def test_finite_corpus_floor_and_retrieval_blend(self) -> None:
        tot, floor = finite_corpus_total_risk(Fraction(1, 5), Fraction(1, 100), Fraction(1, 2))
        self.assertEqual(floor, Fraction(2, 5))
        self.assertGreaterEqual(tot, floor)

        # Retrieval fusion strictly beats standalone predictor
        w_star, mse_star = retrieval_optimal_blend(Fraction(2), Fraction(3, 2), Fraction(1, 4))
        self.assertLess(mse_star, Fraction(4))
        self.assertLess(mse_star, Fraction(9, 4))
        # Verify optimality against alternative weights
        for w in (Fraction(0), Fraction(1), w_star + Fraction(1, 5)):
            mse_w = (1 - w) ** 2 * 4 + w * w * Fraction(9, 4) + 2 * w * (1 - w) * Fraction(1, 4) * 3
            self.assertGreaterEqual(mse_w, mse_star)

    def test_temperature_gap_contraction_and_validation(self) -> None:
        self.assertLess(
            temperature_scaled_gap(Fraction(5), Fraction(1), Fraction(4)),
            temperature_scaled_gap(Fraction(5), Fraction(1), Fraction(2)),
        )
        with self.assertRaises(ValueError):
            retrieval_optimal_blend(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            finite_corpus_total_risk(Fraction(2), Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            temperature_scaled_gap(Fraction(1), Fraction(2), Fraction(0))


if __name__ == "__main__":
    unittest.main()
