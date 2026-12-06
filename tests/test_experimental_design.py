"""Exact rational and numerical unit tests for solved.experimental_design."""

from __future__ import annotations

import itertools
import math
import random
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


def _det_ratio(prior, cands, subset) -> Fraction:
    """Exact det(A + sum_{i in S} v_i v_i^T) / det(A), computed from the matrix itself."""
    mat = [[Fraction(x) for x in row] for row in prior]
    for i in subset:
        mat = mat_add_exact(mat, rank_one_exact(cands[i]))
    det_s, _ = mat_det_and_inv_exact(mat)
    det_0, _ = mat_det_and_inv_exact(prior)
    return det_s / det_0


def _random_instance(rng: random.Random, d: int, m: int):
    # Positive definite prior: B^T B + I with small integer B (exact).
    b = [[rng.randint(-2, 2) for _ in range(d)] for _ in range(d)]
    prior = [
        [sum(b[k][i] * b[k][j] for k in range(d)) + (1 if i == j else 0) for j in range(d)]
        for i in range(d)
    ]
    cands = [[rng.randint(-3, 3) for _ in range(d)] for _ in range(m)]
    return prior, cands


class SetFunctionAndExistenceOracleTests(unittest.TestCase):
    def test_gaussian_mi_set_function_monotone_submodular_exhaustive(self) -> None:
        # f(S) = (1/2) log R(S), R(S) = det(A + sum_S v v^T)/det A. Log-submodularity of f is
        # equivalent to R(T+x)/R(T) <= R(S+x)/R(S) for S subset T (exact rational comparison).
        rng = random.Random(2026)
        for _ in range(12):
            d = rng.choice([1, 2, 3])
            prior, cands = _random_instance(rng, d, 5)
            idx = range(5)
            subsets = [frozenset(c) for r in range(6) for c in itertools.combinations(idx, r)]
            ratio = {s: _det_ratio(prior, cands, sorted(s)) for s in subsets}
            self.assertEqual(ratio[frozenset()], Fraction(1))
            for s in subsets:
                for t in subsets:
                    if s <= t:
                        self.assertLessEqual(ratio[s], ratio[t])  # monotone
                        for x in idx:
                            self.assertLessEqual(
                                ratio[t | {x}] / ratio[t], ratio[s | {x}] / ratio[s]
                            )

    def test_submodularity_equality_iff_orthogonal(self) -> None:
        prior = [[2, 0], [0, 1]]
        # v = (1, 0), w = (0, 5): v^T A^{-1} w = 0, so the marginal gain of v is unchanged.
        r_v = _det_ratio(prior, [[1, 0], [0, 5]], [0])
        r_wv = _det_ratio(prior, [[1, 0], [0, 5]], [0, 1]) / _det_ratio(
            prior, [[1, 0], [0, 5]], [1]
        )
        self.assertEqual(r_v, r_wv)
        # non-orthogonal: strict decrease
        cands = [[1, 1], [0, 1]]
        self.assertLess(
            _det_ratio(prior, cands, [0, 1]) / _det_ratio(prior, cands, [1]),
            _det_ratio(prior, cands, [0]),
        )

    def test_greedy_guarantee_exact_integer_powers(self) -> None:
        # R(S_m)^(k^m) >= R(O)^(k^m - (k-1)^m)  <=>  f(S_m) >= (1 - (1 - 1/k)^m) f(O), exactly.
        rng = random.Random(99)
        for _ in range(10):
            d = rng.choice([2, 3])
            prior, cands = _random_instance(rng, d, 6)
            for k in (1, 2, 3):
                best_opt = max(
                    _det_ratio(prior, cands, c) for c in itertools.combinations(range(6), k)
                )
                chosen: list[int] = []
                for m in range(1, k + 1):
                    gain = {
                        i: _det_ratio(prior, cands, chosen + [i])
                        for i in range(6)
                        if i not in chosen
                    }
                    chosen.append(max(gain, key=lambda i: gain[i]))
                    r_s = _det_ratio(prior, cands, chosen)
                    self.assertGreaterEqual(r_s ** (k**m), best_opt ** (k**m - (k - 1) ** m))

    def test_d_optimal_existence_grid_oracle_quadratic(self) -> None:
        feats = [[1, -1, 1], [1, 0, 0], [1, 1, 1]]  # phi(x) = (1, x, x^2) on {-1, 0, 1}
        denom = 12

        def info(w):
            mat = [[Fraction(0)] * 3 for _ in range(3)]
            for wi, phi in zip(w, feats):
                mat = mat_add_exact(mat, [[wi * x for x in row] for row in rank_one_exact(phi)])
            return mat

        best = Fraction(-1)
        best_w = None
        for a in range(denom + 1):
            for b in range(denom + 1 - a):
                w = [Fraction(a, denom), Fraction(b, denom), Fraction(denom - a - b, denom)]
                try:
                    det, _ = mat_det_and_inv_exact(info(w))
                except ValueError:
                    continue  # singular design
                if det > best:
                    best, best_w = det, w
        self.assertEqual(best_w, [Fraction(1, 3)] * 3)
        det_star, inv_star = mat_det_and_inv_exact(info(best_w))
        leverages = [quad_form_exact(inv_star, phi, phi) for phi in feats]
        self.assertEqual(max(leverages), Fraction(3))  # G-optimal: max leverage = d, exactly
        self.assertEqual(sum(w * q for w, q in zip(best_w, leverages)), Fraction(3))
        # a non-optimal PD design has max leverage > d and smaller determinant
        w_bad = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
        det_bad, inv_bad = mat_det_and_inv_exact(info(w_bad))
        self.assertLess(det_bad, det_star)
        self.assertGreater(max(quad_form_exact(inv_bad, p, p) for p in feats), Fraction(3))

    def test_float_solver_matches_exact_grid_maximum_random_features(self) -> None:
        rng = random.Random(5)
        for _ in range(4):
            feats = [[1, rng.randint(-2, 2)] for _ in range(4)]
            if len({tuple(p) for p in feats}) < 2:
                continue
            res = solve_d_optimal_design([[float(x) for x in p] for p in feats], tol=1e-10)
            grid_best = Fraction(0)
            for a in range(0, 13):
                for b in range(0, 13 - a):
                    for c in range(0, 13 - a - b):
                        w = [
                            Fraction(a, 12),
                            Fraction(b, 12),
                            Fraction(c, 12),
                            Fraction(12 - a - b - c, 12),
                        ]
                        mat = [[Fraction(0)] * 2 for _ in range(2)]
                        for wi, phi in zip(w, feats):
                            mat = mat_add_exact(
                                mat, [[wi * x for x in r] for r in rank_one_exact(phi)]
                            )
                        det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
                        grid_best = max(grid_best, det)
            # sanity (float, non-certificate): solver optimum is at least the best grid design
            self.assertGreaterEqual(math.exp(res.log_det) + 1e-9, float(grid_best))
            self.assertLessEqual(res.duality_gap, 1e-9)

    def test_edge_cases_and_validation(self) -> None:
        # one-dimensional: R(S) = 1 + sum v_i^2 / a, a single candidate
        self.assertEqual(_det_ratio([[2]], [[3]], [0]), Fraction(11, 2))
        self.assertEqual(_det_ratio([[2]], [[0]], [0]), Fraction(1))  # zero design: no gain
        with self.assertRaises(ValueError):
            solve_d_optimal_design([])
        with self.assertRaises(ValueError):
            solve_d_optimal_design([[1.0, 0.0], [1.0]])


if __name__ == "__main__":
    unittest.main()
