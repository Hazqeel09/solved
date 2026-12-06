"""Tests for solved.msa_covariation with independent oracles.

Oracles: reweighting computed from actual random sequences; the chain covariance built from the
structural equations and inverted exactly (the partial correlation is read off the precision
matrix); a seeded Monte Carlo simulation (a sanity check, not a certificate) for the correlation
variance; and brute-force counting of a ranked contact list for the PPV model.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.msa_covariation import (
    chain_covariance,
    cluster_sizes_from_sequences,
    contact_ppv_ratio,
    correlation_sampling_variance,
    effective_depth,
    partial_correlation_three_node,
    partial_covariance,
    precision_matrix,
    schur_precision_2x2,
)


class EffectiveDepthTests(unittest.TestCase):
    def test_bounds_on_random_alignments(self) -> None:
        rng = random.Random(11)
        for _ in range(30):
            n, length = rng.randint(1, 12), rng.randint(1, 8)
            seqs = [[rng.randint(0, 2) for _ in range(length)] for _ in range(n)]
            thr = Fraction(rng.randint(1, 10), 10)
            sizes = cluster_sizes_from_sequences(seqs, thr)
            top = max(sizes)
            neff = effective_depth(sizes)
            self.assertTrue(all(1 <= m <= n for m in sizes))
            self.assertLessEqual(Fraction(n) / top, neff)
            self.assertLessEqual(neff, n)

    def test_extremes(self) -> None:
        # identical sequences, any threshold: one cluster of size n, N_eff = 1
        seqs = [[1, 2, 3]] * 5
        self.assertEqual(effective_depth(cluster_sizes_from_sequences(seqs, Fraction(1))), 1)
        # fully distinct sequences at threshold 1: each its own cluster, N_eff = n
        distinct = [[0, 0], [1, 1], [2, 2]]
        self.assertEqual(effective_depth(cluster_sizes_from_sequences(distinct, Fraction(1))), 3)
        self.assertEqual(effective_depth([Fraction(5)] * 10), 2)
        self.assertEqual(
            effective_depth([Fraction(2), Fraction(4), Fraction(4), Fraction(2)]), Fraction(3, 2)
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            effective_depth([])
        with self.assertRaises(ValueError):
            effective_depth([Fraction(1, 2)])
        with self.assertRaises(ValueError):
            cluster_sizes_from_sequences([], Fraction(1, 2))
        with self.assertRaises(ValueError):
            cluster_sizes_from_sequences([[1, 2], [1]], Fraction(1, 2))
        with self.assertRaises(ValueError):
            cluster_sizes_from_sequences([[1, 2]], Fraction(0))


class MarkovChainTests(unittest.TestCase):
    def test_precision_entry_13_vanishes_and_partial_cov_zero(self) -> None:
        rng = random.Random(3)
        for _ in range(40):
            var1 = Fraction(rng.randint(1, 9), rng.randint(1, 4))
            a = Fraction(rng.randint(-9, 9), rng.randint(1, 4))
            b = Fraction(rng.randint(-9, 9), rng.randint(1, 4))
            v2 = Fraction(rng.randint(1, 9), rng.randint(1, 4))
            v3 = Fraction(rng.randint(1, 9), rng.randint(1, 4))
            cov = chain_covariance(var1, a, v2, b, v3)
            theta = precision_matrix(cov)
            self.assertEqual(theta[0][2], 0)
            self.assertEqual(partial_covariance(cov, 0, 2, 1), 0)
            # the unconditioned covariance is a*b*var1: nonzero iff a, b nonzero
            self.assertEqual(cov[0][2], a * b * var1)
            self.assertEqual(cov[0][2] != 0, a != 0 and b != 0)
            # correlation factorization: r13^2 = r12^2 r23^2
            r12sq = cov[0][1] ** 2 / (cov[0][0] * cov[1][1])
            r23sq = cov[1][2] ** 2 / (cov[1][1] * cov[2][2])
            r13sq = cov[0][2] ** 2 / (cov[0][0] * cov[2][2])
            self.assertEqual(r13sq, r12sq * r23sq)
            # the precision matrix really inverts the covariance
            for i in range(3):
                for j in range(3):
                    prod = sum(cov[i][k] * theta[k][j] for k in range(3))
                    self.assertEqual(prod, int(i == j))

    def test_markov_but_nonlinear_chain_has_nonzero_partial(self) -> None:
        """X2 uniform on {-1,0,1}, X1 = X3 = X2^2 is Markov but not linear: partial cov 2/9."""
        pts = [(Fraction(x * x), Fraction(x), Fraction(x * x)) for x in (-1, 0, 1)]
        mean = [sum(p[i] for p in pts) / 3 for i in range(3)]
        cov = [
            [sum((p[i] - mean[i]) * (p[j] - mean[j]) for p in pts) / 3 for j in range(3)]
            for i in range(3)
        ]
        self.assertEqual(cov[0][1], 0)
        self.assertEqual(partial_covariance(cov, 0, 2, 1), Fraction(2, 9))

    def test_non_chain_has_nonzero_partial(self) -> None:
        # Direct 1-3 coupling: a covariance that is not a chain has nonzero partial covariance.
        cov = [
            [Fraction(1), Fraction(1, 2), Fraction(3, 4)],
            [Fraction(1, 2), Fraction(1), Fraction(1, 2)],
            [Fraction(3, 4), Fraction(1, 2), Fraction(1)],
        ]
        self.assertNotEqual(partial_covariance(cov, 0, 2, 1), 0)
        self.assertNotEqual(precision_matrix(cov)[0][2], 0)

    def test_float_formula_on_chain(self) -> None:
        r12, r23 = 0.7, -0.6
        self.assertAlmostEqual(partial_correlation_three_node(r12, r23, r12 * r23), 0.0, places=15)
        self.assertNotAlmostEqual(partial_correlation_three_node(r12, r23, 0.5), 0.0, places=3)

    def test_degenerate_and_validation(self) -> None:
        # zero noise in X2: X2 is a function of X1, still a chain
        cov = chain_covariance(Fraction(2), Fraction(3), Fraction(0), Fraction(1, 2), Fraction(1))
        self.assertEqual(partial_covariance(cov, 0, 2, 1), 0)
        with self.assertRaises(ValueError):
            chain_covariance(Fraction(0), Fraction(1), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            precision_matrix([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(4)]])
        with self.assertRaises(ValueError):
            precision_matrix([])
        with self.assertRaises(ValueError):
            partial_covariance([[Fraction(0)]], 0, 0, 0)
        with self.assertRaises(ValueError):
            partial_correlation_three_node(1.0, 0.5, 0.5)


class PrecisionTests(unittest.TestCase):
    def test_2x2_against_general_inverse(self) -> None:
        for r in (Fraction(0), Fraction(3, 5), Fraction(-7, 8), Fraction(1, 100)):
            t11, t12 = schur_precision_2x2(r)
            theta = precision_matrix([[Fraction(1), r], [r, Fraction(1)]])
            self.assertEqual((theta[0][0], theta[0][1]), (t11, t12))
            self.assertEqual(t11 * 1 + t12 * r, 1)
            self.assertEqual(t11 * r + t12, 0)
            self.assertGreaterEqual(t11, 1)
            if r != 0:
                self.assertEqual(t12 / t11, -r)
            # Schur complement form
            self.assertEqual(t11, 1 / (1 - r * r))
        with self.assertRaises(ValueError):
            schur_precision_2x2(Fraction(1))
        with self.assertRaises(ValueError):
            schur_precision_2x2(Fraction(-3, 2))


class VarianceTests(unittest.TestCase):
    def test_formula_properties(self) -> None:
        r = Fraction(3, 5)
        v1 = correlation_sampling_variance(r, Fraction(10))
        v2 = correlation_sampling_variance(r, Fraction(25))
        self.assertGreater(v1, v2)
        self.assertEqual(v1, Fraction(16, 25) ** 2 / 10)
        self.assertEqual(correlation_sampling_variance(Fraction(0), Fraction(4)), Fraction(1, 4))
        with self.assertRaises(ValueError):
            correlation_sampling_variance(Fraction(1, 2), Fraction(0))
        with self.assertRaises(ValueError):
            correlation_sampling_variance(Fraction(1), Fraction(5))

    def test_monte_carlo_sanity(self) -> None:
        """Float sanity check (not a certificate): simulated variance near (1-r^2)^2/N."""
        rng = random.Random(2026)
        rho, n, reps = 0.6, 100, 1500
        coef = math.sqrt(1 - rho * rho)
        estimates = []
        for _ in range(reps):
            xs = [rng.gauss(0, 1) for _ in range(n)]
            ys = [rho * x + coef * rng.gauss(0, 1) for x in xs]
            mx, my = sum(xs) / n, sum(ys) / n
            sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
            sxx = sum((x - mx) ** 2 for x in xs)
            syy = sum((y - my) ** 2 for y in ys)
            estimates.append(sxy / math.sqrt(sxx * syy))
        mean = sum(estimates) / reps
        var = sum((e - mean) ** 2 for e in estimates) / (reps - 1)
        predicted = float(correlation_sampling_variance(Fraction(3, 5), Fraction(n)))
        self.assertLess(abs(var - predicted) / predicted, 0.15)


class PPVTests(unittest.TestCase):
    def test_against_ranked_list_counting(self) -> None:
        rng = random.Random(5)
        for _ in range(30):
            t, f0, ftr = rng.randint(1, 30), rng.randint(0, 30), rng.randint(1, 30)
            direct = ["T"] * t + ["B"] * f0
            full = direct + ["X"] * ftr
            ppv_d_count = Fraction(direct.count("T"), len(direct))
            ppv_f_count = Fraction(full.count("T"), len(full))
            ppv_d, ppv_f, ratio = contact_ppv_ratio(Fraction(t), Fraction(f0), Fraction(ftr))
            self.assertEqual((ppv_d, ppv_f), (ppv_d_count, ppv_f_count))
            self.assertLess(ppv_f, ppv_d)
            self.assertEqual(ratio, 1 + Fraction(ftr, t + f0))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            contact_ppv_ratio(Fraction(10), Fraction(2), Fraction(0))
        with self.assertRaises(ValueError):
            contact_ppv_ratio(Fraction(0), Fraction(2), Fraction(1))
        with self.assertRaises(ValueError):
            contact_ppv_ratio(Fraction(1), Fraction(-1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
