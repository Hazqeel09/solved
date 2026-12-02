"""Tests for Kabsch-Umeyama Procrustes rigidity, SO(3) chiral 4*sigma_min gap, and centroid decoupling."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.kabsch_rigid import (
    centroid_translation_decomposition,
    kabsch_aligned_sq_error,
    so3_chiral_trace_and_gap,
)


class KabschRigidTests(unittest.TestCase):
    def test_kabsch_trace_equivalence_and_centroid_decoupling(self) -> None:
        # Exact rational SO(3) rotation (Pythagorean triple 3-4-5 around z-axis)
        rot = [
            [Fraction(3, 5), Fraction(-4, 5), Fraction(0)],
            [Fraction(4, 5), Fraction(3, 5), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
        ]
        xs = [
            [Fraction(1), Fraction(2), Fraction(3)],
            [Fraction(-1), Fraction(4), Fraction(0)],
            [Fraction(2), Fraction(-2), Fraction(1)],
        ]
        ys = [
            [Fraction(0), Fraction(1), Fraction(2)],
            [Fraction(3), Fraction(2), Fraction(-1)],
            [Fraction(-2), Fraction(0), Fraction(4)],
        ]
        direct, via_trace = kabsch_aligned_sq_error(rot, xs, ys)
        self.assertEqual(direct, via_trace)

        trans = [Fraction(1, 2), Fraction(-3, 2), Fraction(2)]
        full, decomp = centroid_translation_decomposition(rot, xs, ys, trans)
        self.assertEqual(full, decomp)

    def test_so3_chiral_4sigma_gap_exact_witnesses(self) -> None:
        # Test three nontrivial exact rational SO(3) rotations
        rotations = [
            [
                [Fraction(3, 5), Fraction(-4, 5), Fraction(0)],
                [Fraction(4, 5), Fraction(3, 5), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1)],
            ],
            [
                [Fraction(1), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(-1), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(-1)],
            ],
            [
                [Fraction(1), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(1), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1)],
            ],
        ]
        s1, s2, s3 = Fraction(5), Fraction(3), Fraction(2)
        for q in rotations:
            res = so3_chiral_trace_and_gap(q, s1, s2, s3)
            self.assertEqual(res["lhs_id"], res["rhs_id"])
            self.assertLessEqual(res["diag_comb"], Fraction(1))
            self.assertLessEqual(res["chiral_trace"], res["so3_ceiling"])
            self.assertEqual(res["sq_err_gap"], 4 * s3)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            so3_chiral_trace_and_gap([[Fraction(1)]], Fraction(3), Fraction(2), Fraction(1))
        with self.assertRaises(ValueError):
            so3_chiral_trace_and_gap(
                [[Fraction(1), Fraction(0), Fraction(0)]] * 3, Fraction(2), Fraction(3), Fraction(1)
            )


if __name__ == "__main__":
    unittest.main()
