"""Edge-case and exact-oracle tests for structural metric barriers."""

from __future__ import annotations

import random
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


def _profile_sq(
    x_pts: list[tuple[int, int]],
    y_pts: list[tuple[int, int]],
    tan_half: Fraction,
    tx: Fraction,
    ty: Fraction,
) -> list[Fraction]:
    """Squared per-residue deviations of Y after an exact rational rotation + translation."""
    c = (1 - tan_half**2) / (1 + tan_half**2)
    s = 2 * tan_half / (1 + tan_half**2)
    out = []
    for (px, py), (qx, qy) in zip(x_pts, y_pts, strict=True):
        rx = c * qx - s * qy + tx
        ry = s * qx + c * qy + ty
        out.append((rx - px) ** 2 + (ry - py) ** 2)
    return out


def _tm_from_sq(sq: list[Fraction], d0_sq: Fraction) -> Fraction:
    return sum(Fraction(1) / (1 + v / d0_sq) for v in sq) / len(sq)


def _gdt_from_sq(sq: list[Fraction]) -> Fraction:
    return sum(Fraction(sum(1 for v in sq if v <= c * c), len(sq)) for c in (1, 2, 4, 8)) / 4


class SuperpositionBruteForceTests(unittest.TestCase):
    """Independent oracle: exhaustive search over a family of exact rational superpositions
    (rotation with rational tan(theta/2), translation grid) in the plane. The optimised TM/GDT
    of this finite family is a lower bound for the true supremum; the RMSD argmin is
    the argmin within the same family."""

    X = [(0, 0), (2, 0), (0, 2), (2, 2), (1, 1), (0, 5)]
    Y = [(0, 0), (2, 0), (0, 2), (2, 2), (1, 1), (12, 5)]

    def _family(self) -> list[tuple[Fraction, Fraction, Fraction, list[Fraction]]]:
        fam = []
        for th in [Fraction(k, 4) for k in range(-2, 3)]:
            for tx2 in range(-8, 3):
                for ty2 in range(-4, 5):
                    tx, ty = Fraction(tx2, 2), Fraction(ty2, 2)
                    fam.append((th, tx, ty, _profile_sq(self.X, self.Y, th, tx, ty)))
        return fam

    def test_rmsd_optimum_loses_tm_and_gdt_within_family(self) -> None:
        fam = self._family()
        best_msd = min(fam, key=lambda e: sum(e[3]))
        best_tm = max(fam, key=lambda e: _tm_from_sq(e[3], Fraction(1)))
        best_gdt = max(fam, key=lambda e: _gdt_from_sq(e[3]))
        self.assertLess(sum(best_msd[3]), sum(best_tm[3]))
        self.assertGreater(
            _tm_from_sq(best_tm[3], Fraction(1)), _tm_from_sq(best_msd[3], Fraction(1))
        )
        self.assertGreater(_gdt_from_sq(best_gdt[3]), _gdt_from_sq(best_msd[3]))

    def test_one_dimensional_conflict_example_by_grid(self) -> None:
        r = [0, 0, 0, 12]
        grid = [Fraction(k, 4) for k in range(-20, 61)]

        def msd(t: Fraction) -> Fraction:
            return sum((x - t) ** 2 for x in r) / 4

        argmin = [t for t in grid if msd(t) == min(msd(u) for u in grid)]
        self.assertEqual(argmin, [Fraction(3)])
        # exact strict uniqueness of the real minimiser: msd(t) - msd(3) = (t - 3)^2
        for t in grid:
            self.assertEqual(msd(t) - msd(Fraction(3)), (t - 3) ** 2)
        profile = lambda t: [abs(Fraction(x) - t) for x in r]  # noqa: E731
        self.assertLess(tm_score_exact(profile(Fraction(3)), 1), tm_score_exact(profile(0), 1))
        self.assertLess(gdt_ts_exact(profile(Fraction(3))), gdt_ts_exact(profile(Fraction(0))))
        self.assertTrue(
            any(
                tm_score_exact(profile(t), 1) > tm_score_exact(profile(Fraction(3)), 1)
                for t in grid
            )
        )

    def test_random_profiles_satisfy_sandwiches_and_markov_floor(self) -> None:
        rng = random.Random(2026)
        for _ in range(80):
            length = rng.randint(1, 12)
            prof = [Fraction(rng.randint(0, 40), rng.randint(1, 5)) for _ in range(length)]
            d0 = Fraction(rng.randint(1, 12), rng.randint(1, 3))
            lo, tm, hi = gdt_tm_layer_cake_bounds_exact(prof, d0)
            self.assertLessEqual(lo, tm)
            self.assertLessEqual(tm, hi)
            for t in (Fraction(1, 2), Fraction(1), Fraction(5, 2), Fraction(8), Fraction(30)):
                lo2, tm2, hi2 = tm_cutoff_sandwich_exact(prof, d0, t)
                self.assertLessEqual(lo2, tm2)
                self.assertLessEqual(tm2, hi2)
            self.assertGreaterEqual(gdt_ts_exact(prof), 1 - Fraction(85, 256) * msd_exact(prof))

    def test_single_element_and_all_zero_boundaries(self) -> None:
        self.assertEqual(tm_score_exact([Fraction(0)], 1), 1)
        self.assertEqual(gdt_ts_exact([Fraction(0)]), 1)
        self.assertEqual(gdt_ts_exact([Fraction(9)]), 0)
        self.assertEqual(msd_exact([Fraction(0)] * 3), 0)


if __name__ == "__main__":
    unittest.main()
