"""Exact rational and numerical unit tests for solved.experimental_design."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.experimental_design import (
    a_d_trace_chain_values,
    effective_independent_batch_size,
    equicorrelated_batch_mi,
    equicorrelated_det_exact,
    greedy_vs_optimal_gaussian_mi,
    info_matrix_float,
    mat_add_exact,
    mat_det_and_inv_exact,
    mat_mul_exact,
    quad_form_exact,
    rank_one_exact,
    sherman_morrison_exact,
    solve_d_optimal_design,
    two_candidate_det_ratio_exact,
)


class ExperimentalDesignTests(unittest.TestCase):
    def test_sherman_morrison_and_matrix_det_lemma_exact(self) -> None:
        a = [
            [Fraction(4), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(3), Fraction(1)],
            [Fraction(0), Fraction(1), Fraction(2)],
        ]
        v = [Fraction(2), Fraction(-1), Fraction(3)]
        u = [Fraction(1), Fraction(2), Fraction(-1)]

        det_a, a_inv = mat_det_and_inv_exact(a)
        b = mat_add_exact(a, rank_one_exact(v))
        det_b, b_inv = mat_det_and_inv_exact(b)

        sm_inv, s = sherman_morrison_exact(a_inv, v)
        self.assertEqual(sm_inv, b_inv)
        self.assertEqual(det_b, det_a * (Fraction(1) + s))

        # Exact predictive variance drop identity
        var_before = quad_form_exact(a_inv, u, u)
        var_after = quad_form_exact(b_inv, u, u)
        cov_uv = quad_form_exact(a_inv, u, v)
        self.assertEqual(var_before - var_after, (cov_uv * cov_uv) / (Fraction(1) + s))
        self.assertGreaterEqual(var_before - var_after, Fraction(0))

        # Verify A * A^-1 = I exactly
        prod = mat_mul_exact(a, a_inv)
        eye = [[Fraction(1) if i == j else Fraction(0) for j in range(3)] for i in range(3)]
        self.assertEqual(prod, eye)

    def test_two_candidate_corr_loss_and_submodularity_exact(self) -> None:
        a = [
            [Fraction(3), Fraction(1)],
            [Fraction(1), Fraction(5)],
        ]
        det_a, a_inv = mat_det_and_inv_exact(a)
        v1 = [Fraction(2), Fraction(1)]
        v2 = [Fraction(1), Fraction(-2)]

        s1 = quad_form_exact(a_inv, v1, v1)
        s2 = quad_form_exact(a_inv, v2, v2)
        c = quad_form_exact(a_inv, v1, v2)

        b12 = mat_add_exact(mat_add_exact(a, rank_one_exact(v1)), rank_one_exact(v2))
        det_b12, _ = mat_det_and_inv_exact(b12)
        self.assertEqual(det_b12 / det_a, two_candidate_det_ratio_exact(s1, s2, c))
        self.assertLessEqual(det_b12 / det_a, (Fraction(1) + s1) * (Fraction(1) + s2))

        # Orthogonal candidates achieve exact equality (zero correlation loss)
        a_diag = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(3)]]
        det_d, d_inv = mat_det_and_inv_exact(a_diag)
        e1 = [Fraction(1), Fraction(0)]
        e2 = [Fraction(0), Fraction(2)]
        self.assertEqual(quad_form_exact(d_inv, e1, e2), Fraction(0))
        b_orth = mat_add_exact(mat_add_exact(a_diag, rank_one_exact(e1)), rank_one_exact(e2))
        det_orth, _ = mat_det_and_inv_exact(b_orth)
        self.assertEqual(
            det_orth / det_d,
            (Fraction(1) + quad_form_exact(d_inv, e1, e1))
            * (Fraction(1) + quad_form_exact(d_inv, e2, e2)),
        )

    def test_equicorrelated_batch_mi_exact_and_monotone(self) -> None:
        # Compare closed form against direct Gauss-Jordan determinant of I_k + K(s, rho)
        for k in (1, 2, 4, 5):
            s = Fraction(3, 2)
            for rho in (Fraction(0), Fraction(1, 3), Fraction(4, 5), Fraction(1)):
                mat = [[Fraction(1) + s if i == j else rho * s for j in range(k)] for i in range(k)]
                det_direct, _ = mat_det_and_inv_exact(mat)
                self.assertEqual(det_direct, equicorrelated_det_exact(k, s, rho))
                self.assertAlmostEqual(
                    equicorrelated_batch_mi(k, float(s), float(rho)),
                    0.5 * math.log(float(det_direct)),
                    places=12,
                )

        # Strict decrease in rho on [0, 1] for k >= 2
        rhos = [0.0, 0.25, 0.5, 0.75, 0.9, 1.0]
        mis = [equicorrelated_batch_mi(8, 4.0, r) for r in rhos]
        for prev, nxt in zip(mis[:-1], mis[1:], strict=True):
            self.assertGreater(prev, nxt)
        self.assertAlmostEqual(effective_independent_batch_size(8, 4.0, 0.0), 8.0, places=12)
        self.assertLess(effective_independent_batch_size(16, 4.0, 0.9), 6.0)

    def test_kiefer_wolfowitz_equivalence_polynomial_designs(self) -> None:
        xs = [-1.0, -0.5, 0.0, 0.5, 1.0]
        # Quadratic (d = 3): exact optimum w* = (1/3, 0, 1/3, 0, 1/3)
        feats_q = [[1.0, x, x * x] for x in xs]
        res_q = solve_d_optimal_design(feats_q, tol=1e-11, max_iter=2000)
        self.assertLessEqual(res_q.duality_gap, 1e-11)
        self.assertAlmostEqual(res_q.max_leverage, 3.0, places=10)
        for idx in (0, 2, 4):
            self.assertAlmostEqual(res_q.weights[idx], 1.0 / 3.0, places=7)
            self.assertAlmostEqual(res_q.leverages[idx], 3.0, places=9)
        for idx in (1, 3):
            self.assertAlmostEqual(res_q.weights[idx], 0.0, places=7)
            self.assertAlmostEqual(res_q.leverages[idx], 69.0 / 32.0, places=7)

        # Cubic (d = 4): exact optimum w* = (1/4, 1/4, 0, 1/4, 1/4)
        feats_c = [[1.0, x, x * x, x**3] for x in xs]
        res_c = solve_d_optimal_design(feats_c, tol=1e-11, max_iter=3000)
        self.assertLessEqual(res_c.duality_gap, 1e-11)
        self.assertAlmostEqual(res_c.max_leverage, 4.0, places=10)
        self.assertAlmostEqual(res_c.weights[2], 0.0, places=7)
        self.assertAlmostEqual(res_c.leverages[2], 34.0 / 9.0, places=7)

        # Verify trace identity sum_i w_i q_i = d for an arbitrary interior design
        w_arb = [0.1, 0.2, 0.3, 0.25, 0.15]
        info_arb = info_matrix_float(feats_q, w_arb)
        _, inv_arb = mat_det_and_inv_exact(
            [[Fraction(v).limit_denominator(10**9) for v in row] for row in info_arb]
        )
        weighted_q = sum(
            wi
            * float(
                quad_form_exact(
                    inv_arb,
                    [Fraction(x).limit_denominator(10**6) for x in phi],
                    [Fraction(x).limit_denominator(10**6) for x in phi],
                )
            )
            for wi, phi in zip(w_arb, feats_q, strict=True)
        )
        self.assertAlmostEqual(weighted_q, 3.0, places=9)

    def test_a_d_trace_chain_and_greedy_submodular_oracle(self) -> None:
        # Anisotropic diagonal precision diag(1, 4, 16)
        lo, mid, hi = a_d_trace_chain_values([[1.0, 0.0, 0.0], [0.0, 4.0, 0.0], [0.0, 0.0, 16.0]])
        self.assertAlmostEqual(lo, 3.0 / 21.0, places=12)
        self.assertAlmostEqual(mid, 0.25, places=12)
        self.assertAlmostEqual(hi, (1.0 + 0.25 + 0.0625) / 3.0, places=12)
        self.assertLess(lo, mid)
        self.assertLess(mid, hi)

        # Isotropic precision achieves exact equality across the chain
        lo_i, mid_i, hi_i = a_d_trace_chain_values([[5.0, 0.0], [0.0, 5.0]])
        self.assertAlmostEqual(lo_i, 0.2, places=12)
        self.assertAlmostEqual(mid_i, 0.2, places=12)
        self.assertAlmostEqual(hi_i, 0.2, places=12)

        # Greedy vs brute-force optimal 2-subset Gaussian MI
        prior = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        cands = [
            [3, 0, 0],
            [2, 2, 0],
            [2, -2, 0],
            [0, 0, 2],
            [2, 1, 1],
            [1, 2, -1],
        ]
        g_idx, g_mi, o_idx, o_mi = greedy_vs_optimal_gaussian_mi(prior, cands, 2)
        self.assertEqual(g_idx, (0, 5))
        self.assertEqual(o_idx, (1, 2))
        self.assertAlmostEqual(o_mi, math.log(9.0), places=12)
        self.assertLess(g_mi, o_mi)
        # Satisfies both finite-k bound (1 - (1 - 1/2)^2 = 0.75) and universal 1 - 1/e
        self.assertGreaterEqual(g_mi, 0.75 * o_mi)
        self.assertGreaterEqual(g_mi, (1.0 - math.exp(-1.0)) * o_mi)

    def test_input_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            equicorrelated_det_exact(0, 1, 0)
        with self.assertRaises(ValueError):
            equicorrelated_det_exact(2, 0, 0)
        with self.assertRaises(ValueError):
            equicorrelated_batch_mi(4, 1.0, 2.5)
        with self.assertRaises(ValueError):
            mat_det_and_inv_exact([[1, 2], [2, 4]])
        with self.assertRaises(ValueError):
            greedy_vs_optimal_gaussian_mi([[1]], [[1]], 2)


if __name__ == "__main__":
    unittest.main()
