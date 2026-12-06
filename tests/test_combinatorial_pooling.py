"""Exact unit tests for combinatorial group testing and pooling barriers (Entry 30)."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.combinatorial_pooling import (
    adaptive_two_cost_exact,
    dilution_pooling_floor_exact,
    dorfman_cost_by_enumeration,
    dorfman_cost_exact,
    info_lower_bound_bits,
    is_d_disjunct,
    min_worst_case_adaptive_tests,
    optimal_adaptive_expected_tests,
    or_decode,
    pool_outcome,
    pooling_cutoffs,
)


class CombinatorialPoolingTests(unittest.TestCase):
    # Float and tolerance checks in this class are non-certificate sanity checks; the exact
    # (Fraction) oracle tests are in IndependentOracleTests below.
    def test_dorfman_and_ungar_cutoffs_and_separation(self) -> None:
        cuts = pooling_cutoffs()
        self.assertAlmostEqual(cuts.dorfman_cutoff, 1.0 - 3.0 ** (-1.0 / 3.0), places=14)
        self.assertAlmostEqual(cuts.ungar_cutoff, (3.0 - 5.0**0.5) / 2.0, places=14)
        self.assertLess(cuts.dorfman_cutoff, cuts.ungar_cutoff)

        # Concrete separation witness p = 1/3 in (0.3066, 0.3820):
        # EVERY Dorfman pool size k >= 2 fails (cost >= 1), while adaptive 2-item beats 2!
        p_mid = Fraction(1, 3)
        for k in range(2, 25):
            self.assertGreaterEqual(dorfman_cost_exact(k, p_mid), Fraction(1))
        self.assertEqual(adaptive_two_cost_exact(p_mid), Fraction(17, 9))
        self.assertLess(adaptive_two_cost_exact(p_mid), Fraction(2))

        # Below Dorfman cutoff: p = 3/10 => (7/10)^3 = 343/1000 > 1/3 => k = 3 wins strictly
        self.assertLess(dorfman_cost_exact(3, Fraction(3, 10)), Fraction(1))

        # Above Ungar cutoff: p = 2/5 > 0.382 => adaptive 2-item fails (>= 2)
        self.assertGreater(adaptive_two_cost_exact(Fraction(2, 5)), Fraction(2))

    def test_disjunct_matrix_exact_one_round_decoding(self) -> None:
        # 1-disjunct (2-constant-weight) matrix: T = 4 tests, n = 6 items (all 2-subsets of Fin 4)
        cols = list(itertools.combinations(range(4), 2))
        matrix = [[t in col for col in cols] for t in range(4)]
        self.assertTrue(is_d_disjunct(matrix, 1))
        self.assertFalse(is_d_disjunct(matrix, 2))
        # Exact zero-error recovery for ALL subsets of size <= 1
        for size in (0, 1):
            for subset in itertools.combinations(range(6), size):
                s = set(subset)
                self.assertEqual(or_decode(matrix, pool_outcome(matrix, s)), s)
        # Information-theoretic bit bound: log2(C(6, 1)) = log2(6) <= 4
        self.assertLessEqual(info_lower_bound_bits(6, 1), 4.0)

    def test_dilution_constrained_pooling_floor(self) -> None:
        p = Fraction(1, 20)
        k_max = 8
        cost_floor, speedup_ceil = dilution_pooling_floor_exact(k_max, p)
        self.assertEqual(cost_floor, Fraction(7, 40))
        self.assertEqual(speedup_ceil, Fraction(40, 7))
        self.assertLess(speedup_ceil, k_max)
        self.assertLess(speedup_ceil, Fraction(1) / p)
        for k in range(2, k_max + 1):
            cost = dorfman_cost_exact(k, p)
            self.assertGreaterEqual(cost, cost_floor)
            self.assertLessEqual(Fraction(1) / cost, speedup_ceil)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            info_lower_bound_bits(3, 4)
        with self.assertRaises(ValueError):
            dorfman_cost_exact(1, Fraction(1, 10))
        with self.assertRaises(ValueError):
            dilution_pooling_floor_exact(1, Fraction(1, 10))
        with self.assertRaises(ValueError):
            is_d_disjunct([], 1)


class IndependentOracleTests(unittest.TestCase):
    def test_dorfman_closed_form_matches_pattern_enumeration(self) -> None:
        for k in range(2, 9):
            for p in (Fraction(1, 100), Fraction(1, 10), Fraction(3, 10), Fraction(1, 3)):
                self.assertEqual(dorfman_cost_exact(k, p), dorfman_cost_by_enumeration(k, p))

    def test_dorfman_cutoff_boundary_scan(self) -> None:
        # (1 - p)^3 <= 1/3 forces cost >= 1 for every pool size; (1 - p)^3 > 1/3 lets k = 3 win.
        for hundredth in range(1, 100):
            p = Fraction(hundredth, 100)
            wall = (1 - p) ** 3 <= Fraction(1, 3)
            costs = [dorfman_cost_exact(k, p) for k in range(2, 60)]
            if wall:
                self.assertTrue(all(c >= 1 for c in costs))
            else:
                self.assertLess(dorfman_cost_exact(3, p), 1)
        # the cutoff 1 - 3^(-1/3) = 0.3066...: p = 30/100 is below it, 31/100 above
        self.assertLess(dorfman_cost_exact(3, Fraction(30, 100)), 1)
        self.assertGreaterEqual(
            min(dorfman_cost_exact(k, Fraction(31, 100)) for k in range(2, 60)), 1
        )

    def test_cube_below_three_power(self) -> None:
        for k in range(2, 200):
            self.assertLessEqual(k**3, 3**k)
        self.assertEqual([k for k in range(2, 200) if k**3 == 3**k], [3])

    def test_pair_cost_matches_exhaustive_adaptive_optimum_for_two_items(self) -> None:
        # For n = 2 the optimum over ALL adaptive strategies is min(2, 1 + 3p - p^2).
        for hundredth in range(1, 100):
            p = Fraction(hundredth, 100)
            self.assertEqual(
                optimal_adaptive_expected_tests(2, p), min(Fraction(2), adaptive_two_cost_exact(p))
            )
        # crossing between 38/100 and 39/100 brackets (3 - sqrt 5)/2 = 0.38196...
        self.assertLess(adaptive_two_cost_exact(Fraction(38, 100)), 2)
        self.assertGreater(adaptive_two_cost_exact(Fraction(39, 100)), 2)

    def test_individual_testing_optimal_above_golden_cutoff_for_small_n(self) -> None:
        # Consistent with Ungar (1960): for p >= (3 - sqrt 5)/2 no strategy beats n tests (n <= 4).
        for n in (1, 2, 3, 4):
            for p in (Fraction(39, 100), Fraction(1, 2), Fraction(7, 10)):
                self.assertEqual(optimal_adaptive_expected_tests(n, p), n)
        # and below the cutoff pooling helps for n = 3, 4
        for n in (3, 4):
            self.assertLess(optimal_adaptive_expected_tests(n, Fraction(1, 10)), n)

    def test_dorfman_never_beats_optimal_adaptive_strategy(self) -> None:
        for p in (Fraction(1, 20), Fraction(1, 10), Fraction(1, 5)):
            opt = optimal_adaptive_expected_tests(3, p)
            self.assertLessEqual(opt, 3 * dorfman_cost_exact(3, p))
            self.assertLessEqual(
                opt, 2 * dorfman_cost_exact(2, p) + 1
            )  # pool a pair, test the third

    def test_counting_bound_against_exhaustive_adaptive_search(self) -> None:
        for n in range(1, 6):
            for d in range(0, n + 1):
                t = min_worst_case_adaptive_tests(n, d)
                self.assertGreaterEqual(2**t, math.comb(n, d))
                self.assertGreaterEqual(t, info_lower_bound_bits(n, d) - 1e-12)
        # binary splitting is optimal for a single defective
        for n in range(1, 6):
            self.assertEqual(
                min_worst_case_adaptive_tests(n, 1), math.ceil(math.log2(n)) if n > 1 else 0
            )

    def test_disjunct_decoding_exhaustive_on_random_matrices(self) -> None:
        rng = random.Random(4)
        found_disjunct = 0
        for _ in range(300):
            t_count, n = rng.randint(3, 8), rng.randint(3, 6)
            matrix = [[rng.random() < 0.4 for _ in range(n)] for _ in range(t_count)]
            for d in (1, 2):
                if is_d_disjunct(matrix, d):
                    found_disjunct += 1
                    for size in range(d + 1):
                        for subset in itertools.combinations(range(n), size):
                            s = set(subset)
                            self.assertEqual(or_decode(matrix, pool_outcome(matrix, s)), s)
                    # outcome vectors of distinct d-subsets are distinct
                    seen = {
                        tuple(pool_outcome(matrix, set(s)))
                        for s in itertools.combinations(range(n), d)
                    }
                    self.assertEqual(len(seen), math.comb(n, d))
                    self.assertGreaterEqual(2**t_count, math.comb(n, d))
        self.assertGreater(found_disjunct, 0)

    def test_identity_matrix_is_disjunct_for_every_d_and_non_disjunct_example_fails(self) -> None:
        n = 5
        identity = [[i == j for j in range(n)] for i in range(n)]
        for d in range(0, n):
            self.assertTrue(is_d_disjunct(identity, d))
        # a single pooled test over everything is not even 1-disjunct, and decoding errs
        pooled = [[True] * 4]
        self.assertFalse(is_d_disjunct(pooled, 1))
        self.assertNotEqual(or_decode(pooled, pool_outcome(pooled, {0})), {0})

    def test_dilution_floor_brute_force(self) -> None:
        for k_max in (2, 3, 5, 8, 16):
            for p in (Fraction(1, 50), Fraction(1, 10), Fraction(1, 4)):
                floor, speed = dilution_pooling_floor_exact(k_max, p)
                best = min(dorfman_cost_exact(k, p) for k in range(2, k_max + 1))
                self.assertGreaterEqual(best, floor)
                self.assertLess(speed, min(k_max, 1 / p))
        with self.assertRaises(ValueError):
            optimal_adaptive_expected_tests(5, Fraction(1, 2))
        with self.assertRaises(ValueError):
            min_worst_case_adaptive_tests(6, 1)
        with self.assertRaises(ValueError):
            dorfman_cost_by_enumeration(1, Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
