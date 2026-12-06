"""Tests for solved.chernoff_stein with brute-force and interval-arithmetic oracles."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction as F

from mpmath import iv

from solved.chernoff_stein import (
    binomial_count_laws,
    chernoff_coefficient_interval,
    iid_law,
    kl_interval,
    length_threshold,
    min_type2_error,
    multiclass_union_bound,
    overlap,
    stein_type2_lower_bound,
    total_error_iid,
)


def _frac(x: F):
    """Point interval enclosing a Fraction."""
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def _rand_dist(rng: random.Random, size: int, allow_zero: bool = True) -> list[F]:
    lo = 0 if allow_zero else 1
    w = [rng.randint(lo, 7) for _ in range(size)]
    if sum(w) == 0:
        w[0] = 1
    s = sum(w)
    return [F(v, s) for v in w]


class NeymanPearsonTests(unittest.TestCase):
    def test_greedy_matches_grid_brute_force(self) -> None:
        """Exact grid search over randomised tests phi in {0,1/4,...,1}^m cannot beat the
        Neyman-Pearson test (minimal q-acceptance subject to p-acceptance >= 1 - eps)."""
        rng = random.Random(1)
        for _ in range(25):
            m = rng.randint(2, 4)
            p, q = _rand_dist(rng, m), _rand_dist(rng, m)
            eps = F(rng.randint(0, 3), 4)
            phi, a, b = min_type2_error(p, q, eps)
            self.assertTrue(all(0 <= v <= 1 for v in phi))
            self.assertGreaterEqual(a, 1 - eps)
            self.assertEqual(a, sum((x * y for x, y in zip(phi, p)), F(0)))
            best = None
            for grid in itertools.product([F(k, 4) for k in range(5)], repeat=m):
                ga = sum((x * y for x, y in zip(grid, p)), F(0))
                if ga >= 1 - eps:
                    gb = sum((x * y for x, y in zip(grid, q)), F(0))
                    best = gb if best is None else min(best, gb)
            self.assertLessEqual(b, best)

    def test_edge_cases(self) -> None:
        p, q = [F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]
        # Identical laws: type-II error equals 1 - eps.
        self.assertEqual(min_type2_error(p, q, F(1, 4))[2], F(3, 4))
        # eps = 1: the trivial test (accept nothing) has type-II error 0.
        self.assertEqual(min_type2_error(p, q, F(1))[2], 0)
        # Mutually singular laws: a perfect test exists.
        phi, a, b = min_type2_error([F(1), F(0)], [F(0), F(1)], F(0))
        self.assertEqual((phi, a, b), ([F(1), F(0)], F(1), F(0)))
        # p positive where q is zero: free acceptance.
        self.assertEqual(min_type2_error([F(1, 2), F(1, 2)], [F(1), F(0)], F(0))[2], F(1))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            min_type2_error([F(1, 2)], [F(1)], F(0))
        with self.assertRaises(ValueError):
            min_type2_error([F(1), F(0)], [F(1, 2), F(1, 2)], F(2))
        with self.assertRaises(ValueError):
            min_type2_error([F(1, 2), F(1, 2)], [F(1, 2), F(1, 4)], F(0))


class ChernoffTests(unittest.TestCase):
    def test_overlap_below_chernoff_coefficient(self) -> None:
        rng = random.Random(2)
        for _ in range(200):
            m = rng.randint(1, 5)
            p, q = _rand_dist(rng, m), _rand_dist(rng, m)
            t = F(rng.choice([1, 2, 3]), 4)
            ov = overlap(p, q)
            coeff = chernoff_coefficient_interval(p, q, t)
            self.assertTrue(_frac(ov).a <= coeff.b)  # a violation would exceed the interval
            self.assertTrue(coeff.a <= 1)  # Holder: coefficient <= 1

    def test_equal_and_disjoint_laws(self) -> None:
        p = [F(1, 3), F(2, 3)]
        coeff = chernoff_coefficient_interval(p, p, F(1, 2))
        self.assertTrue(coeff.a <= 1 <= coeff.b)
        self.assertEqual(overlap(p, p), 1)
        q = [F(0), F(0), F(1)]
        r = [F(1, 2), F(1, 2), F(0)]
        self.assertEqual(overlap(q, r), 0)
        self.assertEqual(float(chernoff_coefficient_interval(q, r, F(1, 2)).b), 0.0)
        self.assertEqual(total_error_iid(q, r, 3), 0)

    def test_iid_total_error_below_power_of_coefficient(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            m = rng.randint(2, 3)
            p, q = _rand_dist(rng, m), _rand_dist(rng, m)
            t = F(1, 2)
            coeff = chernoff_coefficient_interval(p, q, t)
            for length in range(0, 5):
                err = total_error_iid(p, q, length)
                self.assertTrue(_frac(err).a <= (coeff**length).b)
                if length >= 1:
                    self.assertLessEqual(err, total_error_iid(p, q, length - 1))

    def test_length_threshold_certifies_error(self) -> None:
        p, q = [F(9, 10), F(1, 10)], [F(1, 10), F(9, 10)]
        coeff = chernoff_coefficient_interval(p, q, F(1, 2))
        c = float(
            -iv.log(coeff).b
        )  # upper bound on C = -log B; validity is checked by exact enumeration below
        eps = 0.05
        length = math.ceil(length_threshold(c, eps)) + 1
        err = total_error_iid(p, q, length)
        self.assertLessEqual(float(err), eps)

    def test_union_bound_and_validation(self) -> None:
        s, ceil = multiclass_union_bound([0.5, 1.0, 2.0], 3.0)
        self.assertLessEqual(s, ceil)
        self.assertAlmostEqual(
            multiclass_union_bound([0.7], 2.0)[0], multiclass_union_bound([0.7], 2.0)[1]
        )
        self.assertEqual(multiclass_union_bound([1.0, 2.0], 0.0), (2.0, 2.0))
        for bad in (([], 1.0), ([1.0, -1.0], 1.0), ([1.0], -1.0)):
            with self.assertRaises(ValueError):
                multiclass_union_bound(*bad)
        for bad in ((0.0, 0.5), (1.0, 0.0), (1.0, 1.0)):
            with self.assertRaises(ValueError):
                length_threshold(*bad)
        with self.assertRaises(ValueError):
            chernoff_coefficient_interval([F(1)], [F(1)], F(1))


class SteinConverseTests(unittest.TestCase):
    def _check_all(self, p, q, n, tests, eps_values) -> int:
        pn, qn = iid_law(p, n), iid_law(q, n)
        kl = kl_interval(p, q)
        checked = 0
        for phi in tests:
            a = sum((x * y for x, y in zip(phi, pn)), F(0))
            b = sum((x * y for x, y in zip(phi, qn)), F(0))
            if not (0 < b < 1):
                continue
            lhs = _frac(a) * iv.log(1 / _frac(b))
            rhs = n * kl + iv.log(2)
            self.assertLessEqual(lhs.b, rhs.a)  # a log(1/b) <= n KL + log 2, rigorous
            for eps in eps_values:
                if a >= 1 - eps:
                    bound = stein_type2_lower_bound(n, kl, eps)
                    self.assertTrue(_frac(b).b >= bound.a)
            checked += 1
        return checked

    def test_converse_over_all_deterministic_tests(self) -> None:
        p, q = [F(3, 5), F(2, 5)], [F(1, 4), F(3, 4)]
        n = 3
        tests = [
            [F(1) if (mask >> i) & 1 else F(0) for i in range(2**n)] for mask in range(2 ** (2**n))
        ]
        count = self._check_all(p, q, n, tests, [F(0), F(1, 10), F(1, 2), F(9, 10)])
        self.assertGreater(count, 200)

    def test_converse_over_randomised_grid_three_letters(self) -> None:
        p, q = [F(1, 2), F(1, 4), F(1, 4)], [F(1, 5), F(2, 5), F(2, 5)]
        n = 2
        grid = [F(k, 3) for k in range(4)]
        rng = random.Random(77)
        tests = [[rng.choice(grid) for _ in range(3**n)] for _ in range(150)]
        self.assertGreater(self._check_all(p, q, n, tests, [F(0), F(1, 3)]), 100)

    def test_converse_against_optimal_np_tests(self) -> None:
        rng = random.Random(5)
        for _ in range(30):
            m = rng.randint(2, 3)
            p, q = _rand_dist(rng, m), _rand_dist(rng, m, allow_zero=False)
            n = rng.randint(1, 3)
            pn, qn = iid_law(p, n), iid_law(q, n)
            kl = kl_interval(p, q)
            for eps in (F(0), F(1, 5), F(1, 2), F(4, 5)):
                _, _, b = min_type2_error(pn, qn, eps)
                if b > 0:
                    bound = stein_type2_lower_bound(n, kl, eps)
                    self.assertTrue(_frac(b).b >= bound.a)

    def test_exponent_approaches_kl_float_illustration(self) -> None:
        """Float illustration (not a certificate, not a proof of the asymptotic theorem):
        -(1/n) log beta_n of the optimal test at fixed eps stays below the converse bound
        (KL + log 2 / n) / (1 - eps) and the gap to KL shrinks as n grows."""
        p, q = F(3, 5), F(2, 5)
        kl = float(kl_interval([p, 1 - p], [q, 1 - q]).mid)
        eps = F(1, 10)
        gaps = []
        for n in (80, 640):
            pk, qk = binomial_count_laws(p, q, n)
            _, _, b = min_type2_error(pk, qk, eps)
            expo = -(math.log(b.numerator) - math.log(b.denominator)) / n
            self.assertLessEqual(expo, (kl + math.log(2) / n) / float(1 - eps))
            gaps.append(abs(expo - kl))
        self.assertGreater(gaps[0], gaps[1])

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            stein_type2_lower_bound(-1, iv.mpf(0), F(0))
        with self.assertRaises(ValueError):
            stein_type2_lower_bound(1, iv.mpf(0), F(1))
        with self.assertRaises(ValueError):
            kl_interval([F(1, 2), F(1, 2)], [F(1), F(0)])
        with self.assertRaises(ValueError):
            binomial_count_laws(F(0), F(1, 2), 3)
        with self.assertRaises(ValueError):
            iid_law([F(1, 2)], 2)
        # KL(p||p) = 0 and the bound reduces to exp(-log 2 /(1-eps)).
        zero = kl_interval([F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)])
        self.assertTrue(zero.a <= 0 <= zero.b)


if __name__ == "__main__":
    unittest.main()
