"""Edge-case and exact-oracle tests for structural metric barriers."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.structural_metrics import (
    cutoff_fraction_exact,
    gdt_tm_layer_cake_bounds_exact,
    gdt_ts_exact,
    msd_exact,
    outlier_decoupling_witness,
    structural_metric_certificate,
    superposition_conflict_witness,
    tm_cutoff_sandwich_exact,
    tm_score_exact,
)


class StructuralMetricsTests(unittest.TestCase):
    def test_gdt_tm_layer_cake_bridge(self) -> None:
        dists = [Fraction(0), Fraction(3, 2), Fraction(3), Fraction(6), Fraction(10)]
        lo, tm, hi = gdt_tm_layer_cake_bounds_exact(dists, Fraction(3))
        self.assertLessEqual(lo, tm)
        self.assertLessEqual(tm, hi)
        # Tightness at exact threshold boundary points d = (1, 2, 4, 8): lower bound equals TM!
        lo_b, tm_b, hi_b = gdt_tm_layer_cake_bounds_exact([1, 2, 4, 8], Fraction(3))
        self.assertEqual(lo_b, tm_b)
        self.assertLess(tm_b, hi_b)

    def test_jensen_equality_for_constant_deviations(self) -> None:
        cert = structural_metric_certificate([Fraction(3, 2)] * 5, Fraction(2))
        self.assertEqual(cert.tm_score, cert.tm_jensen_lower)
        self.assertGreaterEqual(cert.gdt_ts, cert.gdt_markov_lower)

    def test_jensen_strict_inequality_for_heterogeneous_deviations(self) -> None:
        cert = structural_metric_certificate([0, 0, 1, 5, 10], Fraction(3))
        self.assertGreater(cert.tm_score, cert.tm_jensen_lower)
        self.assertGreaterEqual(cert.gdt_ts, cert.gdt_markov_lower)

    def test_cutoff_sandwich_exact_bounds(self) -> None:
        dists = [Fraction(0), Fraction(1, 2), Fraction(2), Fraction(5), Fraction(9)]
        for t in (Fraction(0), Fraction(1), Fraction(2), Fraction(4), Fraction(8)):
            lo, tm, hi = tm_cutoff_sandwich_exact(dists, Fraction(3), t)
            self.assertLessEqual(lo, tm)
            self.assertLessEqual(tm, hi)
        # Tightness at zero deviations
        lo0, tm0, hi0 = tm_cutoff_sandwich_exact([0, 0, 0], Fraction(2), Fraction(1))
        self.assertEqual(tm0, Fraction(1))
        self.assertEqual(hi0, Fraction(1))
        self.assertEqual(lo0, Fraction(4, 5))

    def test_gdt_ts_markov_floor_small_and_large_msd(self) -> None:
        # Exact zero deviations
        self.assertEqual(gdt_ts_exact([0, 0, 0]), Fraction(1))
        # Boundary values right on thresholds 1, 2, 4, 8
        dists = [1, 2, 4, 8]
        cert = structural_metric_certificate(dists, Fraction(2))
        self.assertEqual(cert.cutoff_fractions[0][1], Fraction(1, 4))
        self.assertEqual(cert.cutoff_fractions[1][1], Fraction(2, 4))
        self.assertEqual(cert.cutoff_fractions[2][1], Fraction(3, 4))
        self.assertEqual(cert.cutoff_fractions[3][1], Fraction(4, 4))
        self.assertEqual(cert.gdt_ts, Fraction(5, 8))
        self.assertGreaterEqual(cert.gdt_ts, cert.gdt_markov_lower)
        # Small deviations where Markov floor is nontrivial and positive
        small = structural_metric_certificate([Fraction(1, 2), Fraction(1, 2)], Fraction(1))
        self.assertEqual(small.gdt_markov_lower, 1 - Fraction(85, 256) * Fraction(1, 4))
        self.assertGreater(small.gdt_markov_lower, Fraction(9, 10))
        self.assertGreaterEqual(small.gdt_ts, small.gdt_markov_lower)

    def test_outlier_decoupling_witness(self) -> None:
        for length in (2, 5, 50):
            cert = outlier_decoupling_witness(length, Fraction(100), Fraction(1))
            self.assertGreaterEqual(cert.msd, Fraction(10000))
            self.assertGreaterEqual(cert.tm_score, 1 - Fraction(1, length))
            self.assertGreaterEqual(cert.gdt_ts, 1 - Fraction(1, length))

    def test_superposition_conflict_witness(self) -> None:
        opt, core = superposition_conflict_witness()
        self.assertEqual(opt.msd, Fraction(27))
        self.assertEqual(core.msd, Fraction(36))
        self.assertLess(opt.msd, core.msd)
        self.assertLess(opt.tm_score, core.tm_score)
        self.assertLess(opt.gdt_ts, core.gdt_ts)
        self.assertEqual(opt.gdt_ts, Fraction(3, 8))
        self.assertEqual(core.gdt_ts, Fraction(3, 4))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            tm_score_exact([], 1)
        with self.assertRaises(ValueError):
            tm_score_exact([1], 0)
        with self.assertRaises(ValueError):
            msd_exact([-1])
        with self.assertRaises(ValueError):
            cutoff_fraction_exact([1], -1)
        with self.assertRaises(ValueError):
            outlier_decoupling_witness(1, 10, 1)
        with self.assertRaises(TypeError):
            msd_exact([True])  # type: ignore[list-item]


if __name__ == "__main__":
    unittest.main()
