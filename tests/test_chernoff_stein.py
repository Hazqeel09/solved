"""Unit tests for solved.chernoff_stein."""

from __future__ import annotations

import math
import unittest

from solved.chernoff_stein import (
    min_document_length,
    multiclass_union_bound,
    overlap_and_chernoff,
)


class ChernoffSteinTests(unittest.TestCase):
    def test_overlap_chernoff_doc_len_and_union(self) -> None:
        p = [0.7, 0.2, 0.1]
        q = [0.2, 0.5, 0.3]
        for t in (0.2, 0.5, 0.8):
            ov, ch = overlap_and_chernoff(p, q, t)
            self.assertLessEqual(ov, ch + 1e-15)
        _, b_coef = overlap_and_chernoff(p, q, 0.5)
        c_exp = -math.log(b_coef)
        l_min = min_document_length(c_exp, 0.01)
        self.assertAlmostEqual(math.exp(-l_min * c_exp), 0.01, places=14)

        exact_s, ceil_s = multiclass_union_bound([0.2, 0.35, 0.5], 10.0)
        self.assertLessEqual(exact_s, ceil_s + 1e-15)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            overlap_and_chernoff([], [], 0.5)
        with self.assertRaises(ValueError):
            min_document_length(0.0, 0.05)
        with self.assertRaises(ValueError):
            multiclass_union_bound([], 5.0)


if __name__ == "__main__":
    unittest.main()
