"""Tests for floating-point precision, hybrid trunk-denoiser drift, and sub-ULP barriers."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.precision_drift import (
    contractive_error_envelope,
    double_rounding_witness,
    higham_gamma_bound,
    hybrid_trunk_diffusion_bound,
    nearest_grid_point,
    product_relative_error,
)


class PrecisionDriftTests(unittest.TestCase):
    def test_higham_gamma_bound_exact_and_edge_cases(self) -> None:
        self.assertEqual(higham_gamma_bound(0, Fraction(1, 100)), Fraction(0))
        u = Fraction(1, 256)
        deltas = [u, -u, u, u, -u, u]
        err = product_relative_error(deltas)
        gamma = higham_gamma_bound(len(deltas), u)
        self.assertLessEqual(err, gamma)
        # All-positive worst case stays strictly below gamma_K
        pos_deltas = [u] * 10
        self.assertLessEqual(product_relative_error(pos_deltas), higham_gamma_bound(10, u))

    def test_hybrid_trunk_diffusion_bound_exact_replay(self) -> None:
        eps_trunk = Fraction(1, 100)
        lipschitz = [Fraction(6, 5), Fraction(1, 2), Fraction(3, 2)]
        u_denoiser = Fraction(1, 1000)
        step_mags = [Fraction(2), Fraction(3), Fraction(1)]
        e = eps_trunk
        for L, M in zip(lipschitz, step_mags, strict=True):
            e = L * e + u_denoiser * M
        bound = hybrid_trunk_diffusion_bound(eps_trunk, lipschitz, u_denoiser, step_mags)
        self.assertEqual(e, bound)
        # Zero steps reduces to eps_trunk
        self.assertEqual(hybrid_trunk_diffusion_bound(eps_trunk, [], u_denoiser, []), eps_trunk)

    def test_sub_ulp_stagnation_and_double_rounding(self) -> None:
        u = Fraction(1, 128)
        w = Fraction(3)
        delta = Fraction(3, 1024)  # < u/2 = 4/1024
        self.assertEqual(nearest_grid_point(w + delta, u), w)
        self.assertEqual(nearest_grid_point(w - delta, u), w)
        for k in (-3, -2, -1, 1, 2, 3):
            self.assertLess(abs((w + delta) - w), abs((w + delta) - (w + k * u)))

        wit = double_rounding_witness(Fraction(1, 16), Fraction(1, 64))
        self.assertEqual(wit["stage1_err"], Fraction(1, 128))
        self.assertEqual(wit["stage2_err"], Fraction(1, 32))
        self.assertEqual(wit["total_err"], Fraction(5, 128))
        self.assertGreater(wit["total_err"], wit["single_bound"])

    def test_contractive_fixed_point_envelope(self) -> None:
        e0 = Fraction(5)
        rho = Fraction(3, 4)
        eta = Fraction(1, 10)
        e = e0
        for step in range(8):
            finite_b, asymp_b = contractive_error_envelope(e0, rho, eta, step)
            self.assertEqual(e, finite_b)
            self.assertLessEqual(finite_b, asymp_b)
            e = rho * e + eta

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            higham_gamma_bound(4, Fraction(1, 4))
        with self.assertRaises(ValueError):
            contractive_error_envelope(Fraction(1), Fraction(1), Fraction(0), 2)
        with self.assertRaises(ValueError):
            nearest_grid_point(Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            double_rounding_witness(Fraction(1), Fraction(0))


if __name__ == "__main__":
    unittest.main()
