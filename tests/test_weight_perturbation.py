"""Edge-case and exact-oracle tests for compositional weight-perturbation barriers."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.weight_perturbation import (
    argmax_margin_certificate_exact,
    deep_composition_bound_exact,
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
        self.assertLessEqual(float(prod), exp_ceil)

    def test_uniform_quantization_ceiling_and_widening(self) -> None:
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


if __name__ == "__main__":
    unittest.main()
