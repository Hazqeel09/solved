"""Edge-case and exact-oracle tests for compositional weight-perturbation barriers."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.weight_perturbation import (
    argmax_margin_certificate_exact,
    deep_composition_bound_exact,
    net2wider_exact,
    residual_amplification_exact,
    schur_spectral_certificate_exact,
    uniform_quantization_ceiling_exact,
)


class WeightPerturbationTests(unittest.TestCase):
    def test_schur_spectral_bound_exact_witnesses(self) -> None:
        # Orthogonal-like scaled matrix [[3, 0], [0, 4]]: ||A||_1 = 4, ||A||_inf = 4 => bound = 16
        cert = schur_spectral_certificate_exact([[3, 0], [0, 4]])
        self.assertEqual(cert.l1_norm, Fraction(4))
        self.assertEqual(cert.linf_norm, Fraction(4))
        self.assertEqual(cert.schur_sq_bound, Fraction(16))
        self.assertEqual(cert.frobenius_sq, Fraction(25))
        # Rectangular matrix [[1, -2, 3], [4, 0, -1]]
        rect = schur_spectral_certificate_exact([[1, -2, 3], [4, 0, -1]])
        self.assertEqual(rect.linf_norm, Fraction(6))
        self.assertEqual(rect.l1_norm, Fraction(5))
        self.assertEqual(rect.schur_sq_bound, Fraction(30))
        # Check ||A x||_2^2 <= ||A||_1 ||A||_inf ||x||_2^2 on explicit vector
        x = (Fraction(1), Fraction(-1), Fraction(2))
        ax = (1 - (-2) + 6, 4 + 0 - 2)
        ax_sq = sum(v * v for v in ax)
        x_sq = sum(v * v for v in x)
        self.assertLessEqual(ax_sq, rect.schur_sq_bound * x_sq)

    def test_deep_composition_telescoping_and_residual(self) -> None:
        # Depth 3: e_3 <= eps_0 * L_1 * L_2 + eps_1 * L_2 + eps_2
        bound = deep_composition_bound_exact(
            [Fraction(2), Fraction(3), Fraction(5)],
            [Fraction(1, 10), Fraction(1, 5), Fraction(1, 2)],
        )
        expected = Fraction(1, 10) * 15 + Fraction(1, 5) * 5 + Fraction(1, 2)
        self.assertEqual(bound, expected)
        # Depth 0 -> 0
        self.assertEqual(deep_composition_bound_exact([], []), Fraction(0))
        # Residual exponential amplification
        prod, exp_ceil = residual_amplification_exact(
            [Fraction(1, 4), Fraction(1, 2), Fraction(1, 10)]
        )
        self.assertEqual(prod, Fraction(5, 4) * Fraction(3, 2) * Fraction(11, 10))
        # non-certificate sanity check (float): the exact product stays below exp(sum alpha)
        self.assertLessEqual(float(prod), exp_ceil)

    def test_uniform_quantization_ceiling_worst_case(self) -> None:
        ceil = uniform_quantization_ceiling_exact(4, 8, Fraction(1, 16))
        self.assertEqual(ceil, Fraction(32, 4) * Fraction(1, 256))
        # Exact worst-case matrix with every entry = delta / 2 attains Frobenius^2 and Schur!
        delta = Fraction(1, 4)
        half = delta / 2
        worst = [[half, -half, half], [-half, half, -half]]
        cert = schur_spectral_certificate_exact(worst)
        bound = uniform_quantization_ceiling_exact(2, 3, delta)
        self.assertEqual(cert.frobenius_sq, bound)
        self.assertEqual(cert.schur_sq_bound, bound)

    def test_argmax_margin_stability_and_tightness(self) -> None:
        y_star, margin, ok = argmax_margin_certificate_exact(
            [Fraction(5), Fraction(2), Fraction(1)], Fraction(1)
        )
        self.assertEqual(y_star, 0)
        self.assertEqual(margin, Fraction(3))
        self.assertTrue(ok)
        # Exact tightness at margin == 2 * delta: strict stability fails!
        _, margin_tie, ok_tie = argmax_margin_certificate_exact(
            [Fraction(2), Fraction(0)], Fraction(1)
        )
        self.assertEqual(margin_tie, Fraction(2))
        self.assertFalse(ok_tie)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            schur_spectral_certificate_exact([])
        with self.assertRaises(ValueError):
            deep_composition_bound_exact([1], [1, 2])
        with self.assertRaises(ValueError):
            residual_amplification_exact([-1])
        with self.assertRaises(ValueError):
            uniform_quantization_ceiling_exact(0, 2, 1)
        with self.assertRaises(ValueError):
            argmax_margin_certificate_exact([1], 0)

    def test_quantization_ceiling_against_actual_rounding(self) -> None:
        rng = random.Random(99)
        for delta in (Fraction(1, 4), Fraction(1, 3), Fraction(2)):
            m, n = 3, 4
            w = [[Fraction(rng.randint(-100, 100), 17) for _ in range(n)] for _ in range(m)]
            err = [
                [delta * round(x / delta) - x for x in row]  # round-to-nearest on the grid
                for row in w
            ]
            self.assertTrue(all(abs(e) <= delta / 2 for row in err for e in row))
            cert = schur_spectral_certificate_exact(err)
            ceiling = uniform_quantization_ceiling_exact(m, n, delta)
            self.assertLessEqual(cert.frobenius_sq, ceiling)
            self.assertLessEqual(cert.schur_sq_bound, ceiling)
        # attained when every entry is exactly delta/2
        full = [[Fraction(1, 8)] * 2 for _ in range(3)]
        self.assertEqual(
            schur_spectral_certificate_exact(full).frobenius_sq,
            uniform_quantization_ceiling_exact(3, 2, Fraction(1, 4)),
        )

    def test_schur_bound_random_vectors(self) -> None:
        rng = random.Random(4)
        for _ in range(50):
            a = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(2)]
            x = [rng.randint(-3, 3) for _ in range(3)]
            cert = schur_spectral_certificate_exact(a)
            ax = [sum(a[i][j] * x[j] for j in range(3)) for i in range(2)]
            self.assertLessEqual(
                sum(v * v for v in ax), cert.schur_sq_bound * sum(v * v for v in x)
            )

    def test_net2wider_function_preserving(self) -> None:
        rng = random.Random(8)
        acts = (lambda t: t * t, lambda t: max(Fraction(0), t), lambda t: t / (1 + abs(t)))
        for _ in range(30):
            n, d, o = 3, 2, 2
            w = [[Fraction(rng.randint(-3, 3)) for _ in range(d)] for _ in range(n)]
            b = [Fraction(rng.randint(-3, 3), 2) for _ in range(n)]
            u = [[Fraction(rng.randint(-3, 3)) for _ in range(n)] for _ in range(o)]
            x = [Fraction(rng.randint(-5, 5), 3) for _ in range(d)]
            rep = [0, 1, 2] + [rng.randrange(n) for _ in range(rng.randint(0, 4))]
            rng.shuffle(rep)
            for act in acts:
                orig, wide = net2wider_exact(rep, w, b, u, x, act)
                self.assertEqual(orig, wide)
        # k-copy special case, identity replication, and a non-surjective map is rejected
        orig, wide = net2wider_exact(
            [0, 0, 0, 1], [[1], [2]], [0, 1], [[1, 1]], [Fraction(2)], lambda t: t * t
        )
        self.assertEqual(orig, wide)
        with self.assertRaises(ValueError):
            net2wider_exact([0, 0], [[1], [2]], [0, 1], [[1, 1]], [1], lambda t: t)
        with self.assertRaises(ValueError):
            net2wider_exact([0, 5], [[1]], [0], [[1]], [1], lambda t: t)

    def test_depth_recursion_against_simulated_errors(self) -> None:
        # Independent oracle: simulate the recursion e_{k+1} = L_k e_k + eps_k (equality) and a
        # slack variant; the telescoping sum equals the former and bounds the latter.
        rng = random.Random(31)
        for _ in range(40):
            depth = rng.randint(0, 6)
            lip = [Fraction(rng.randint(0, 4), 2) for _ in range(depth)]
            eps = [Fraction(rng.randint(0, 5), 3) for _ in range(depth)]
            e_tight = Fraction(0)
            e_slack = Fraction(0)
            for k in range(depth):
                e_tight = lip[k] * e_tight + eps[k]
                e_slack = (
                    lip[k] * e_slack + eps[k] - Fraction(rng.randint(0, 1), 5) * min(eps[k], 1)
                )
            bound = deep_composition_bound_exact(lip, eps)
            self.assertEqual(e_tight, bound)
            self.assertLessEqual(e_slack, bound)

    @staticmethod
    def _norm_bounds(q: Fraction) -> tuple[Fraction, Fraction]:
        # rational lower and upper bounds of sqrt(q) (scale 10^6)
        scale = 10**6
        s = math.isqrt(int(q * scale * scale))
        return Fraction(s, scale), Fraction(s + 1, scale)

    def test_relu_layer_drift_against_actual_evaluation(self) -> None:
        rng = random.Random(77)
        relu = lambda z: max(Fraction(0), z)  # noqa: E731
        for _ in range(60):
            m, n = 3, 3
            w = [[Fraction(rng.randint(-3, 3)) for _ in range(n)] for _ in range(m)]
            w2 = [[w[i][j] + Fraction(rng.randint(-1, 1), 4) for j in range(n)] for i in range(m)]
            b = [Fraction(rng.randint(-3, 3)) for _ in range(m)]
            b2 = [b[i] + Fraction(rng.randint(-1, 1), 3) for i in range(m)]
            x = [Fraction(rng.randint(-3, 3)) for _ in range(n)]
            x2 = [x[j] + Fraction(rng.randint(-1, 1), 2) for j in range(n)]
            diff_w = [[w2[i][j] - w[i][j] for j in range(n)] for i in range(m)]
            l_w2 = self._norm_bounds(schur_spectral_certificate_exact(w2).schur_sq_bound)[1]
            l_d = self._norm_bounds(schur_spectral_certificate_exact(diff_w).schur_sq_bound)[1]

            def affine(mat, vec, bias):
                return [
                    relu(sum((mat[i][j] * vec[j] for j in range(n)), Fraction(0)) + bias[i])
                    for i in range(m)
                ]

            drift_sq = sum(
                (a - c) ** 2 for a, c in zip(affine(w2, x2, b2), affine(w, x, b), strict=True)
            )

            def norm_up(v):
                return self._norm_bounds(sum((t * t for t in v), Fraction(0)))[1]

            rhs = (
                l_w2 * norm_up([a - c for a, c in zip(x2, x)])
                + l_d * norm_up(x)
                + norm_up([a - c for a, c in zip(b2, b)])
            )
            self.assertLessEqual(self._norm_bounds(drift_sq)[0], rhs)


if __name__ == "__main__":
    unittest.main()
