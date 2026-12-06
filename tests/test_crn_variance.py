"""Tests for solved.crn_variance against independent enumeration oracles."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F
from itertools import product

from solved.crn_variance import (
    antithetic_mean_variance,
    antithetic_pair_mean_variance,
    covariance,
    crn_difference_variance,
    expect,
    independent_difference_variance,
    independent_pair_mean_variance,
    paired_difference_variance,
    seat_swapped_diff,
    stratified_sampling_variance,
    stratified_variance_decomp,
    stratum_stats,
    total_variance_parts,
    variance,
)


def rand_pmf(rng: random.Random, n: int) -> list[F]:
    raw = [rng.randint(0, 6) for _ in range(n)]
    if sum(raw) == 0:
        raw[0] = 1
    tot = sum(raw)
    return [F(r, tot) for r in raw]


def sym_pmf(rng: random.Random, n: int) -> list[F]:
    half = [rng.randint(1, 5) for _ in range((n + 1) // 2)]
    raw = half + half[: n // 2][::-1]
    tot = sum(raw)
    return [F(r, tot) for r in raw]


def monotone_sequences(n: int, top: int):
    for seq in product(range(top + 1), repeat=n):
        if all(seq[i] <= seq[i + 1] for i in range(n - 1)):
            yield [F(x) for x in seq]


class CRNTests(unittest.TestCase):
    def test_difference_identity_and_independent_value(self) -> None:
        rng = random.Random(7)
        for _ in range(40):
            n = rng.randint(1, 5)
            p = rand_pmf(rng, n)
            f = [F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
            g = [F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
            crn = paired_difference_variance(p, f, g)
            self.assertEqual(crn, variance(p, f) + variance(p, g) - 2 * covariance(p, f, g))
            # independent coupling enumerated on the product space
            ind = independent_difference_variance(p, f, g)
            self.assertEqual(ind, variance(p, f) + variance(p, g))
            self.assertEqual(crn < ind, covariance(p, f, g) > 0)
            # Cauchy-Schwarz
            self.assertLessEqual(covariance(p, f, g) ** 2, variance(p, f) * variance(p, g))

    def test_crn_extremes(self) -> None:
        p = [F(1, 4)] * 4
        f = [F(1), F(2), F(5), F(9)]
        self.assertEqual(paired_difference_variance(p, f, f), 0)  # Y = X attains the bound
        neg = [-v for v in f]
        self.assertEqual(covariance(p, f, neg), -variance(p, f))
        # constant variable: zero variance, zero covariance
        c = [F(3)] * 4
        self.assertEqual(variance(p, c), 0)
        self.assertEqual(covariance(p, f, c), 0)

    def test_antithetic_exhaustive_monotone(self) -> None:
        rng = random.Random(11)
        count = 0
        for n in (2, 3, 4, 5):
            sigma = list(range(n))[::-1]
            for _ in range(4):
                p = sym_pmf(rng, n)
                for f in monotone_sequences(n, 3):
                    anti = antithetic_pair_mean_variance(p, f, sigma)
                    indep = independent_pair_mean_variance(p, f)
                    self.assertEqual(indep, variance(p, f) / 2)
                    self.assertLessEqual(anti, indep)
                    cov = covariance(p, f, [f[sigma[i]] for i in range(n)])
                    self.assertLessEqual(cov, 0)
                    self.assertEqual(anti, (variance(p, f) + cov) / 2)
                    count += 1
        self.assertGreater(count, 300)

    def test_antithetic_attainment_and_counterexample(self) -> None:
        p = [F(1, 3)] * 3
        sigma = [2, 1, 0]
        f = [F(0), F(1), F(2)]
        self.assertEqual(antithetic_pair_mean_variance(p, f, sigma), 0)
        self.assertEqual(independent_pair_mean_variance(p, f), F(1, 3))
        # equality case: constant f
        c = [F(5)] * 3
        self.assertEqual(
            antithetic_pair_mean_variance(p, c, sigma), independent_pair_mean_variance(p, c)
        )
        # non-monotone f: antithetic is worse than independent
        h = [F(0), F(1), F(0)]
        self.assertEqual(antithetic_pair_mean_variance(p, h, sigma), F(2, 9))
        self.assertEqual(independent_pair_mean_variance(p, h), F(1, 9))

    def test_antithetic_input_validation(self) -> None:
        p = [F(1, 3)] * 3
        f = [F(0), F(1), F(2)]
        with self.assertRaises(ValueError):
            antithetic_pair_mean_variance(p, f, [1, 2, 0])  # not an involution
        with self.assertRaises(ValueError):
            antithetic_pair_mean_variance([F(1, 2), F(1, 4), F(1, 4)], f, [1, 0, 2])
        with self.assertRaises(ValueError):
            expect([F(1, 2), F(1, 3)], [F(1), F(2)])  # does not sum to 1
        with self.assertRaises(ValueError):
            expect([F(1, 2), F(1, 2)], [F(1)])

    def test_total_variance_and_stratified_sampling(self) -> None:
        rng = random.Random(3)
        for _ in range(25):
            n = rng.randint(2, 6)
            p = rand_pmf(rng, n)
            strata = [rng.randint(0, 2) for _ in range(n)]
            f = [F(rng.randint(-5, 5)) for _ in range(n)]
            within, between = total_variance_parts(p, strata, f)
            self.assertEqual(within + between, variance(p, f))
            self.assertGreaterEqual(between, 0)
            self.assertLessEqual(within, variance(p, f))
            st = stratum_stats(p, strata, f)
            self.assertEqual(sum(w for w, _, _ in st.values()), 1)
            self.assertEqual(
                (within == variance(p, f)),
                all(m == expect(p, f) for w, m, _ in st.values() if w != 0),
            )

    def test_proportional_stratified_sampling_enumerated(self) -> None:
        # strata weights 1/2, 1/2; n = 4 draws, proportional allocation n_i = 2.
        p = [F(1, 4)] * 4
        strata = [0, 0, 1, 1]
        f = [F(0), F(2), F(5), F(9)]
        within, between = total_variance_parts(p, strata, f)
        n = 4
        strat = stratified_sampling_variance(p, strata, f, {0: 2, 1: 2})
        self.assertEqual(strat, within / n)
        # unstratified: mean of n iid draws has variance Var f / n (enumerated for n = 2)
        self.assertEqual(independent_pair_mean_variance(p, f), variance(p, f) / 2)
        self.assertEqual(variance(p, f) / n - strat, between / n)
        self.assertGreater(between, 0)
        # equal stratum means: no gain
        f2 = [F(0), F(4), F(2), F(2)]
        w2, b2 = total_variance_parts(p, strata, f2)
        self.assertEqual(b2, 0)
        self.assertEqual(
            stratified_sampling_variance(p, strata, f2, {0: 2, 1: 2}), variance(p, f2) / 4
        )
        with self.assertRaises(ValueError):
            stratified_sampling_variance(p, strata, f, {0: 2})

    def test_scalar_forms(self) -> None:
        v_ind, v_crn = crn_difference_variance(F(2), F(2), F(3, 4))
        self.assertEqual(v_ind / v_crn, F(4))
        self.assertEqual(antithetic_mean_variance(F(3), F(-1)), 0)
        self.assertLess(
            antithetic_mean_variance(F(2), F(-1, 2)), antithetic_mean_variance(F(2), F(0))
        )
        self.assertEqual(seat_swapped_diff(F(7), F(3), F(5, 2)), F(4))
        self.assertEqual(seat_swapped_diff(F(7), F(3), F(0)), F(4))
        w, b, t = stratified_variance_decomp([F(1, 2), F(1, 2)], [F(0), F(2)], [F(1), F(3)])
        self.assertEqual((w, b, t), (F(2), F(1), F(3)))
        # desync jump 2 (rho_sync - rho_desync) sx sy
        sx, sy = F(3), F(2)
        _, v_sync = crn_difference_variance(sx, sy, F(1, 2))
        _, v_des = crn_difference_variance(sx, sy, F(-1, 4))
        self.assertEqual(v_des - v_sync, 2 * (F(1, 2) + F(1, 4)) * sx * sy)
        for bad in (
            lambda: crn_difference_variance(F(0), F(1), F(0)),
            lambda: crn_difference_variance(F(1), F(1), F(2)),
            lambda: antithetic_mean_variance(F(1), F(-2)),
            lambda: stratified_variance_decomp([F(1, 2)], [F(0)], [F(0)]),
            lambda: stratified_variance_decomp([], [], []),
        ):
            with self.assertRaises(ValueError):
                bad()


if __name__ == "__main__":
    unittest.main()
