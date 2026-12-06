"""Tests for distillation identities, corpus arithmetic, retrieval blending, softmax, pigeonhole."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction as F

import mpmath as mp

from solved.distill_corpus import (
    cross_entropy_kl_decomp,
    finite_corpus_total_risk,
    min_separation,
    pigeonhole_error_floor,
    retrieval_optimal_blend,
    softmax,
    temperature_scaled_gap,
)
from solved.mpmath_scope import iv_workdps


class DistillationTests(unittest.TestCase):
    @iv_workdps(30)
    def test_cross_entropy_identity_interval_arithmetic(self) -> None:
        # rigorous: mpmath.iv enclosure of H(p,q) - H(p) - KL(p||q) contains 0
        iv = mp.iv
        p = [iv.mpf(1) / 2, iv.mpf(1) / 4, iv.mpf(1) / 4]
        q = [iv.mpf(1) / 5, iv.mpf(3) / 10, iv.mpf(1) / 2]
        h = -sum(a * iv.log(a) for a in p)
        ce = -sum(a * iv.log(b) for a, b in zip(p, q, strict=True))
        kl = sum(a * iv.log(a / b) for a, b in zip(p, q, strict=True))
        diff = ce - h - kl
        self.assertTrue(diff.a <= 0 <= diff.b)
        self.assertGreater(kl.a, 0)

    def test_decomposition_and_teacher_transfer_float_sanity(self) -> None:
        rng = random.Random(1)
        for _ in range(30):
            n = rng.randint(2, 6)

            def dist() -> list[float]:
                w = [rng.random() + 0.05 for _ in range(n)]
                return [x / sum(w) for x in w]

            p, qt, qs = dist(), dist(), dist()
            d = cross_entropy_kl_decomp(p, qt, qs)
            self.assertAlmostEqual(d["H_student"], d["H_p"] + d["KL_student"], places=9)
            self.assertAlmostEqual(
                d["H_student"] - d["H_teacher"], d["KL_student"] - d["KL_teacher"], places=9
            )
            self.assertGreaterEqual(d["KL_student"], -1e-12)
        d = cross_entropy_kl_decomp([0.5, 0.5], [0.3, 0.7], [0.3, 0.7])
        self.assertAlmostEqual(d["H_student"] - d["H_teacher"], 0.0)
        self.assertAlmostEqual(
            cross_entropy_kl_decomp([0.5, 0.5], [0.5, 0.5], [0.5, 0.5])["KL_student"], 0.0
        )
        with self.assertRaises(ValueError):
            cross_entropy_kl_decomp([0.5, 0.5], [0.0, 1.0], [0.5, 0.5])
        with self.assertRaises(ValueError):
            cross_entropy_kl_decomp([1.0], [0.5, 0.5], [0.5, 0.5])

    def test_finite_corpus_floor(self) -> None:
        total, floor = finite_corpus_total_risk(F(3, 4), F(1, 10), F(2))
        self.assertEqual((total, floor), (F(3, 40) + F(1, 2), F(1, 2)))
        self.assertGreaterEqual(total, floor)
        self.assertEqual(finite_corpus_total_risk(F(1), F(1, 5), F(2))[0], F(1, 5))  # full coverage
        self.assertEqual(finite_corpus_total_risk(F(0), F(0), F(2))[0], 2)  # no coverage
        for bad in ((F(-1, 2), F(0), F(1)), (F(2), F(0), F(1)), (F(1, 2), F(2), F(1))):
            with self.assertRaises(ValueError):
                finite_corpus_total_risk(*bad)


class RetrievalBlendTests(unittest.TestCase):
    @staticmethod
    def _mse_from_joint_law(a: F, b: F, rho_num: F, w: F) -> F:
        """Oracle: E[((1-w) e0 + w er)^2] for e0, er on a finite joint law with
        Var e0 = a^2, Var er = b^2, correlation rho (exact): e0 = a x, er = b (rho x + s y)
        where x, y are independent fair signs and s = sqrt(1 - rho^2) taken rational."""
        rho, s = rho_num  # pair (rho, s) with rho^2 + s^2 = 1
        tot = F(0)
        for x, y in itertools.product((1, -1), repeat=2):
            e0, er = a * x, b * (rho * x + s * y)
            tot += ((1 - w) * e0 + w * er) ** 2
        return tot / 4

    def test_optimal_blend_against_finite_law_and_grid(self) -> None:
        for a, b, rs in (
            (F(2), F(3), (F(3, 5), F(4, 5))),
            (F(1), F(1), (F(0), F(1))),
            (F(5, 2), F(1, 2), (F(-5, 13), F(12, 13))),
            (F(1), F(4), (F(-3, 5), F(4, 5))),
        ):
            rho = rs[0]
            w_star, v_star = retrieval_optimal_blend(a, b, rho)
            self.assertEqual(self._mse_from_joint_law(a, b, rs, w_star), v_star)
            self.assertLessEqual(v_star, min(a * a, b * b))
            for k in range(-20, 41):
                w = F(k, 20)
                v = self._mse_from_joint_law(a, b, rs, w)
                d = a * a + b * b - 2 * rho * a * b
                self.assertEqual(v, v_star + d * (w - w_star) ** 2)
                self.assertGreaterEqual(v, v_star)

    def test_validation(self) -> None:
        for bad in (
            (F(0), F(1), F(0)),
            (F(1), F(1), F(1)),
            (F(1), F(1), F(-1)),
            (F(1), F(-1), F(0)),
        ):
            with self.assertRaises(ValueError):
                retrieval_optimal_blend(*bad)


class SoftmaxTests(unittest.TestCase):
    @mp.workdps(40)
    def test_log_odds_equal_gap_over_temperature(self) -> None:
        z = [mp.mpf(x) for x in ("2.5", "-1", "0.25", "4")]
        for t in (mp.mpf("0.3"), mp.mpf(1), mp.mpf(7)):
            e = [mp.exp(v / t) for v in z]
            s = sum(e)
            p = [v / s for v in e]
            for i, j in itertools.permutations(range(4), 2):
                self.assertLess(abs(mp.log(p[i] / p[j]) - (z[i] - z[j]) / t), mp.mpf("1e-30"))
            self.assertLess(abs(sum(p) - 1), mp.mpf("1e-30"))

    def test_float_softmax_matches_and_contracts(self) -> None:
        z = [3.0, 1.0, -2.0]
        for t1, t2 in ((0.5, 1.0), (1.0, 4.0), (4.0, 100.0)):
            p1, p2 = softmax(z, t1), softmax(z, t2)
            self.assertAlmostEqual(sum(p1), 1.0)
            for i, j in itertools.combinations(range(3), 2):
                g1 = abs(math.log(p1[i] / p1[j]))
                g2 = abs(math.log(p2[i] / p2[j]))
                self.assertLess(g2, g1)
                self.assertAlmostEqual(g1, abs(z[i] - z[j]) / t1)
                self.assertEqual(p1[i] > p1[j], z[i] > z[j])  # order preserved
        # equal logits: the strict contraction hypothesis z_i != z_j fails and the gap stays 0
        self.assertEqual(temperature_scaled_gap(F(1), F(1), F(2)), 0)
        self.assertEqual(temperature_scaled_gap(F(3), F(1), F(2)), 1)
        self.assertLess(
            temperature_scaled_gap(F(3), F(1), F(4)), temperature_scaled_gap(F(3), F(1), F(2))
        )
        for bad in ((F(1), F(2), F(0)), (F(1), F(2), F(-1))):
            with self.assertRaises(ValueError):
                temperature_scaled_gap(*bad)
        with self.assertRaises(ValueError):
            softmax([], 1.0)
        with self.assertRaises(ValueError):
            softmax([1.0], 0.0)


class PigeonholeTests(unittest.TestCase):
    @staticmethod
    def _best_worst_error(points: list[F], k: int) -> F:
        """Brute force over ALL encoders (functions to k cells) with optimal decoders: for each
        cell the best codeword is the midpoint of its extreme points, error half its spread."""
        best = None
        for enc in itertools.product(range(k), repeat=len(points)):
            worst = F(0)
            for c in range(k):
                cell = [p for p, e in zip(points, enc, strict=True) if e == c]
                if cell:
                    worst = max(worst, (max(cell) - min(cell)) / 2)
            best = worst if best is None else min(best, worst)
        assert best is not None
        return best

    def test_floor_is_valid_and_attained(self) -> None:
        cases = [
            ([F(0), F(1), F(2)], 2),  # attained: optimal worst error = 1/2 = delta/2
            ([F(0), F(1), F(3)], 2),  # attained again
            ([F(0), F(1), F(5), F(6)], 2),  # attained again
            ([F(0), F(2), F(4), F(6), F(8)], 3),
            (
                [F(0), F(1), F(10), F(11), F(20)],
                2,
            ),  # strictly slack (the floor is not always attained)
        ]
        for pts, k in cases:
            floor = pigeonhole_error_floor(pts, k)
            opt = self._best_worst_error(pts, k)
            self.assertGreaterEqual(opt, floor)
        self.assertEqual(self._best_worst_error([F(0), F(1), F(2)], 2), F(1, 2))
        self.assertEqual(pigeonhole_error_floor([F(0), F(1), F(2)], 2), F(1, 2))
        self.assertGreater(
            self._best_worst_error([F(0), F(1), F(10), F(11), F(20)], 2),
            pigeonhole_error_floor([F(0), F(1), F(10), F(11), F(20)], 2),
        )

    def test_random_points_floor(self) -> None:
        rng = random.Random(4)
        for _ in range(15):
            pts = sorted({F(rng.randint(0, 40), rng.randint(1, 3)) for _ in range(5)})
            if len(pts) < 3:
                continue
            k = rng.randint(1, len(pts) - 1)
            self.assertGreaterEqual(self._best_worst_error(pts, k), pigeonhole_error_floor(pts, k))

    def test_edge_cases(self) -> None:
        self.assertEqual(min_separation([F(3), F(0), F(1)]), 1)
        self.assertEqual(min_separation([F(1), F(1)]), 0)  # coincident: floor is vacuous
        for pts, k in (([F(0), F(1)], 2), ([F(0), F(1)], 0), ([F(0)], 1)):
            with self.assertRaises(ValueError):
                pigeonhole_error_floor(pts, k)
        with self.assertRaises(ValueError):
            min_separation([F(1)])


if __name__ == "__main__":
    unittest.main()
