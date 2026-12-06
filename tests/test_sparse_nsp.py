"""Tests for solved.sparse_nsp.

Independent oracles: exact kernels/ranks (Fractions), brute-force enumeration of s-sparse integer
vectors for l0 uniqueness, exact l1 minimisation over a one-dimensional solution set by
breakpoints, and exact RIP via principal minors.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction as F
from itertools import combinations

from solved.sparse_nsp import (
    check_nsp_ratio,
    grid_collision_free,
    is_unique_l1_minimizer_on_line,
    l0_unique,
    l1_l2_ratio_check,
    l1_minimizers_on_line,
    l1_norm,
    mat_vec,
    nsp_holds_strict,
    nullspace,
    rank,
    rip_holds,
    robust_nsp_error_ceiling,
    spark,
    support,
    worst_nsp_ratio,
)


def fm(rows):
    return [[F(v) for v in r] for r in rows]


def random_matrix(rng, m, n, lo=-1, hi=1):
    return fm([[rng.randint(lo, hi) for _ in range(n)] for _ in range(m)])


def kernel_vector(A):
    ns = nullspace(A)
    assert len(ns) == 1
    return ns[0]


class LinearAlgebra(unittest.TestCase):
    def test_nullspace_is_kernel_and_rank_nullity(self):
        rng = random.Random(1)
        for _ in range(60):
            m, n = rng.randint(1, 4), rng.randint(1, 6)
            A = random_matrix(rng, m, n, -3, 3)
            ns = nullspace(A)
            self.assertEqual(rank(A) + len(ns), n)
            for v in ns:
                self.assertTrue(all(c == 0 for c in mat_vec(A, v)))

    def test_spark_known(self):
        self.assertEqual(spark(fm([[1, 0, 1], [0, 1, 1]])), 3)
        self.assertEqual(spark(fm([[1, 1], [0, 0]])), 2)  # parallel columns
        self.assertEqual(spark(fm([[1, 0], [0, 1]])), None)  # independent columns
        self.assertEqual(spark(fm([[0, 1], [0, 1]])), 1)  # zero column

    def test_validation(self):
        with self.assertRaises(ValueError):
            nullspace([])
        with self.assertRaises(ValueError):
            mat_vec(fm([[1, 2]]), [F(1)])
        with self.assertRaises(ValueError):
            l0_unique(fm([[1, 2]]), -1)
        with self.assertRaises(ValueError):
            rip_holds(fm([[1, 2]]), 1, F(-1))
        with self.assertRaises(ValueError):
            l1_minimizers_on_line([F(1)], [F(0)])
        with self.assertRaises(ValueError):
            worst_nsp_ratio([F(1), F(2)], 3)
        with self.assertRaises(ValueError):
            nsp_holds_strict([F(0), F(0)], 1)
        self.assertIsNone(worst_nsp_ratio([F(1), F(2)], 2))
        with self.assertRaises(ValueError):
            check_nsp_ratio([F(1), F(2)], [5])
        with self.assertRaises(ValueError):
            check_nsp_ratio([F(1), F(0)], [0])  # complement norm zero
        with self.assertRaises(ValueError):
            robust_nsp_error_ceiling(F(1), F(1))


class NullSpaceProperty(unittest.TestCase):
    def test_nsp_iff_unique_l1_recovery_kernel_dim_one(self):
        """NSP(s) (ratio < 1) <=> every s-sparse x is the unique l1 minimiser (brute force)."""
        rng = random.Random(42)
        checked_nsp = checked_fail = 0
        for _ in range(60):
            n = rng.randint(3, 5)
            A = random_matrix(rng, n - 1, n, -2, 2)
            if rank(A) != n - 1:
                continue
            v = kernel_vector(A)
            for s in range(1, n):
                has_nsp = nsp_holds_strict(v, s)
                if has_nsp:
                    checked_nsp += 1
                    for _ in range(25):
                        k = rng.randint(0, s)
                        idx = rng.sample(range(n), k)
                        x = [F(0)] * n
                        for i in idx:
                            x[i] = F(rng.randint(-5, 5), rng.randint(1, 3))
                        self.assertTrue(is_unique_l1_minimizer_on_line(x, v))
                else:
                    checked_fail += 1
                    # witness from the converse proof: x = v_S for a worst S
                    best = max(
                        combinations(range(n), s),
                        key=lambda S: sum(abs(v[i]) for i in S),
                    )
                    x = [v[i] if i in best else F(0) for i in range(n)]
                    self.assertLessEqual(len(support(x)), s)
                    self.assertFalse(is_unique_l1_minimizer_on_line(x, v))
        self.assertGreater(checked_nsp, 10)
        self.assertGreater(checked_fail, 10)

    def test_boundary_ratio_one_is_not_strict_nsp(self):
        A = fm([[1, 1, 0], [0, 0, 1]])
        v = kernel_vector(A)  # (-1, 1, 0) up to sign
        self.assertEqual(worst_nsp_ratio(v, 1), 1)
        self.assertFalse(is_unique_l1_minimizer_on_line([F(1), F(0), F(0)], v))
        # but the (non-strict) rho=1 NSP only gives a non-unique minimiser, still of equal l1 norm
        best, ts = l1_minimizers_on_line([F(1), F(0), F(0)], v)
        self.assertEqual(best, 1)
        self.assertGreater(len(ts), 1)

    def test_check_nsp_ratio_example(self):
        self.assertEqual(check_nsp_ratio([F(1), F(-2), F(1)], [0]), F(1, 3))


class RobustStability(unittest.TestCase):
    def test_error_bound_holds_for_every_l1_minimiser(self):
        rng = random.Random(9)
        cases = 0
        for _ in range(80):
            n = rng.randint(3, 5)
            A = random_matrix(rng, n - 1, n, -2, 2)
            if rank(A) != n - 1:
                continue
            v = kernel_vector(A)
            for s in range(1, n):
                rho = worst_nsp_ratio(v, s)
                if rho is None or rho >= 1:
                    continue
                for _ in range(10):
                    x = [F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(n)]
                    order = sorted(range(n), key=lambda i: -abs(x[i]))
                    S = set(order[:s])  # best s-term approximation
                    tail = sum((abs(x[i]) for i in range(n) if i not in S), F(0))
                    _, ts = l1_minimizers_on_line(x, v)
                    for t in ts:
                        xhat = [a + t * b for a, b in zip(x, v)]
                        self.assertEqual(mat_vec(A, xhat), mat_vec(A, x))
                        err = l1_norm([a - b for a, b in zip(xhat, x)])
                        self.assertLessEqual(err, robust_nsp_error_ceiling(rho, tail))
                        cases += 1
        self.assertGreater(cases, 100)

    def test_ceiling_values_and_exact_recovery(self):
        self.assertEqual(robust_nsp_error_ceiling(F(0), F(5)), F(10))
        self.assertEqual(robust_nsp_error_ceiling(F(1, 3), F(1)), F(4))  # (4/3)/(2/3) * 2
        self.assertEqual(robust_nsp_error_ceiling(F(1, 2), F(0)), 0)  # exactly sparse -> exact
        with self.assertRaises(ValueError):
            robust_nsp_error_ceiling(F(-1, 2), F(1))


class L0AndSpark(unittest.TestCase):
    def test_l0_unique_iff_spark_exceeds_2s_against_brute_force(self):
        rng = random.Random(77)
        seen = {True: 0, False: 0}
        for _ in range(14):
            m, n = rng.randint(2, 3), rng.randint(4, 5)
            A = random_matrix(rng, m, n)
            for s in (1, 2):
                bound = 2 if m == 2 else 3
                brute = grid_collision_free(A, s, bound)
                self.assertEqual(l0_unique(A, s), brute, msg=(A, s))
                seen[brute] += 1
        self.assertGreater(seen[True], 0)
        self.assertGreater(seen[False], 0)

    def test_measurement_lower_bound_random(self):
        rng = random.Random(5)
        hits = 0
        for _ in range(150):
            m, n = rng.randint(1, 5), rng.randint(1, 7)
            A = random_matrix(rng, m, n)
            for s in range(0, 4):
                if l0_unique(A, s):
                    self.assertGreaterEqual(m, min(2 * s, n))
                    hits += 1
                elif m < min(2 * s, n):
                    pass  # consistent: non-uniqueness is forced
        self.assertGreater(hits, 50)

    def test_lower_bound_is_attained_vandermonde(self):
        # m = 2s rows suffice: Vandermonde with distinct nodes has spark m+1 = 2s+1.
        for s in (1, 2):
            m, n = 2 * s, 2 * s + 3
            A = fm([[(j + 1) ** i for j in range(n)] for i in range(m)])
            self.assertEqual(spark(A), m + 1)
            self.assertTrue(l0_unique(A, s))
        # one row fewer cannot work
        A = fm([[(j + 1) ** i for j in range(5)] for i in range(3)])
        self.assertFalse(l0_unique(A, 2))

    def test_s_zero_and_full_support_edge_cases(self):
        A = fm([[1, 2, 3]])
        self.assertTrue(l0_unique(A, 0))  # only x = 0
        self.assertTrue(grid_collision_free(A, 0, 3))
        self.assertFalse(l0_unique(A, 1))  # 1 row, 3 columns: spark 2 <= 2


class RestrictedIsometry(unittest.TestCase):
    def test_known_rip_values(self):
        I3 = fm([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
        self.assertTrue(rip_holds(I3, 3, F(0)))
        twice = fm([[2, 0], [0, 2]])
        self.assertFalse(rip_holds(twice, 1, F(2)))
        self.assertTrue(rip_holds(twice, 1, F(3)))
        self.assertTrue(rip_holds(twice, 2, F(3)))
        # s = 0: vacuous
        self.assertTrue(rip_holds(twice, 0, F(0)))

    def test_rip_below_one_implies_l0_uniqueness_and_row_bound(self):
        rng = random.Random(31)
        found = 0
        for _ in range(150):
            m, n = rng.randint(2, 6), rng.randint(2, 4)
            A = random_matrix(rng, m, n)
            col = max(sum(A[r][c] ** 2 for r in range(m)) for c in range(n))
            if col == 0:
                continue
            scale = F(round(1000 / math.sqrt(col)), 1000)  # rational, columns of norm ~ 1
            A = [[scale * v for v in row] for row in A]
            for s in (1, 2):
                for delta in (F(1, 2), F(3, 4), F(9, 10), F(99, 100)):
                    if rip_holds(A, 2 * s, delta):
                        found += 1
                        self.assertTrue(l0_unique(A, s))
                        self.assertGreaterEqual(m, min(2 * s, n))
        self.assertGreater(found, 5)

    def test_kernel_sparse_vector_violates_rip_for_every_delta_below_one(self):
        A = fm([[1, 1, 0, 0], [0, 0, 1, 1]])  # (1,-1,0,0) in kernel, 2-sparse
        for delta in (F(0), F(1, 2), F(999, 1000)):
            self.assertFalse(rip_holds(A, 2, delta))
        # RIP at delta = 1 does not force injectivity (hypothesis delta < 1 is needed)
        B = fm([[1, 1]])
        self.assertTrue(rip_holds(B, 2, F(1)))
        self.assertFalse(l0_unique(B, 1))


class SparsityCap(unittest.TestCase):
    def test_l1_l2_ratio_random_and_tight_flat_vector(self):
        rng = random.Random(3)
        for _ in range(100):
            vec = [rng.uniform(-3, 3) for _ in range(rng.randint(1, 8))]
            l1, cap = l1_l2_ratio_check(vec)
            self.assertLessEqual(l1, cap + 1e-12)
        l1, cap = l1_l2_ratio_check([2.0, -2.0, 2.0, -2.0])
        self.assertTrue(math.isclose(l1, cap))  # equality for a flat vector
        with self.assertRaises(ValueError):
            l1_l2_ratio_check([])


if __name__ == "__main__":
    unittest.main()
