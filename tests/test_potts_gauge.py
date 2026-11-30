"""Exact unit tests for Potts zero-sum gauge and Chow-Liu tree KL optimality (Entry 31)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.potts_gauge import (
    log_partition_bregman_kl,
    pairwise_kl_pythagorean,
    zero_sum_gauge_exact,
)


class PottsGaugeTests(unittest.TestCase):
    def test_zero_sum_gauge_pythagorean_optimality(self) -> None:
        j_mat = [
            [Fraction(3), Fraction(1), Fraction(5)],
            [Fraction(-2), Fraction(4), Fraction(1)],
            [Fraction(6), Fraction(0), Fraction(-3)],
        ]
        res = zero_sum_gauge_exact(j_mat)
        # Zero row sums and zero column sums
        for row in res.j_tilde:
            self.assertEqual(sum(row), 0)
        for b in range(3):
            self.assertEqual(sum(res.j_tilde[a][b] for a in range(3)), 0)
        # Exact Pythagorean Frobenius identity
        self.assertEqual(res.frob_original, res.frob_zero_sum + res.frob_gauge_excess)
        self.assertGreater(res.frob_gauge_excess, 0)

        # Any gauge shift J'(a, b) = J(a, b) + f(a) + g(b) projects to the SAME J_tilde
        f_shift = [Fraction(7), Fraction(-4), Fraction(2)]
        g_shift = [Fraction(-1), Fraction(5), Fraction(9)]
        j_shifted = [[j_mat[a][b] + f_shift[a] + g_shift[b] for b in range(3)] for a in range(3)]
        res_shift = zero_sum_gauge_exact(j_shifted)
        self.assertEqual(res_shift.j_tilde, res.j_tilde)
        self.assertGreaterEqual(res_shift.frob_original, res.frob_zero_sum)

        # Boltzmann invariance check
        h1 = [0.4, -0.2, 0.9]
        h2 = [-0.5, 0.7, 0.1]
        j_f = [[float(v) for v in row] for row in j_mat]
        jt_f = [[float(v) for v in row] for row in res.j_tilde]
        r_means = [sum(row) / 3.0 for row in j_f]
        c_means = [sum(j_f[a][b] for a in range(3)) / 3.0 for b in range(3)]
        h1_t = [h1[a] + r_means[a] for a in range(3)]
        h1_t = [v - sum(h1_t) / 3.0 for v in h1_t]
        h2_t = [h2[b] + c_means[b] for b in range(3)]
        h2_t = [v - sum(h2_t) / 3.0 for v in h2_t]
        z_orig = sum(math.exp(h1[a] + h2[b] + j_f[a][b]) for a in range(3) for b in range(3))
        z_new = sum(math.exp(h1_t[a] + h2_t[b] + jt_f[a][b]) for a in range(3) for b in range(3))
        for a in range(3):
            for b in range(3):
                p_orig = math.exp(h1[a] + h2[b] + j_f[a][b]) / z_orig
                p_new = math.exp(h1_t[a] + h2_t[b] + jt_f[a][b]) / z_new
                self.assertAlmostEqual(p_orig, p_new, places=13)

    def test_multi_information_pythagorean_floor(self) -> None:
        joint = [[0.35, 0.10], [0.15, 0.40]]
        r1 = [0.6, 0.4]
        r2 = [0.3, 0.7]
        kl_prod, mi, kl1, kl2 = pairwise_kl_pythagorean(joint, r1, r2)
        self.assertAlmostEqual(kl_prod, mi + kl1 + kl2, places=14)
        self.assertGreater(mi, 0.0)
        self.assertGreater(kl_prod, mi)

    def test_log_partition_bregman_kl_convexity(self) -> None:
        phi = [-2.0, 0.5, 1.0, 3.0]
        breg, kl = log_partition_bregman_kl(phi, 0.3, 1.2)
        self.assertAlmostEqual(breg, kl, places=14)
        self.assertGreater(kl, 0.0)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            zero_sum_gauge_exact([])
        with self.assertRaises(ValueError):
            pairwise_kl_pythagorean([[0.5, 0.5]], [1.0, 0.0], [0.5, 0.5])
        with self.assertRaises(ValueError):
            log_partition_bregman_kl([], 0.0, 1.0)


if __name__ == "__main__":
    unittest.main()
