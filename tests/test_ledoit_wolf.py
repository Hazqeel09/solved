"""Tests for solved.ledoit_wolf: first-principles enumeration oracle for the shrinkage risk."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction as F

from solved.ledoit_wolf import (
    expected_matrix,
    frobenius_sq,
    gram_rank,
    iid_sample_covariance_law,
    mat_sub,
    matrix_rank,
    mp_edge_ratio,
    oracle_shrinkage,
    ridge_ratio,
    scaled_identity,
    shrinkage_risk,
    shrunk_condition_number,
)

POINTS = [(F(0), F(0)), (F(1), F(2)), (F(3), F(1))]
PROBS = [F(1, 2), F(1, 4), F(1, 4)]


class OracleShrinkageTests(unittest.TestCase):
    def setUp(self) -> None:
        self.law, self.sigma = iid_sample_covariance_law(POINTS, PROBS, 3)

    def test_sample_covariance_is_unbiased_by_enumeration(self) -> None:
        """The hypothesis of the theorem, verified from first principles (27 samples)."""
        self.assertEqual(len(self.law), 27)
        self.assertEqual(expected_matrix(self.law), self.sigma)

    def test_risk_formula_equals_brute_force_expectation(self) -> None:
        mu = F(3, 2)
        a2, b2, _, _ = oracle_shrinkage(self.law, self.sigma, mu)
        for rho in (F(0), F(1), F(1, 3), F(-1, 2), F(5, 4), F(7, 10)):
            self.assertEqual(
                shrinkage_risk(self.law, self.sigma, mu, rho), (1 - rho) ** 2 * b2 + rho**2 * a2
            )

    def test_minimiser_and_value(self) -> None:
        mu = F(3, 2)
        a2, b2, rho_star, risk_star = oracle_shrinkage(self.law, self.sigma, mu)
        self.assertEqual(shrinkage_risk(self.law, self.sigma, mu, rho_star), risk_star)
        self.assertTrue(0 < rho_star < 1)
        self.assertLess(risk_star, min(a2, b2))
        # No point of a fine rational grid beats rho_star; only rho_star attains the minimum.
        for k in range(-20, 41):
            rho = F(k, 20)
            r = shrinkage_risk(self.law, self.sigma, mu, rho)
            self.assertGreaterEqual(r, risk_star)
            if r == risk_star:
                self.assertEqual(rho, rho_star)

    def test_endpoint_risks(self) -> None:
        mu = F(1)
        a2, b2, _, _ = oracle_shrinkage(self.law, self.sigma, mu)
        self.assertEqual(shrinkage_risk(self.law, self.sigma, mu, F(0)), b2)
        self.assertEqual(shrinkage_risk(self.law, self.sigma, mu, F(1)), a2)

    def test_degenerate_cases(self) -> None:
        # Deterministic S = Sigma, mu I != Sigma: beta2 = 0, so rho* = 0 and risk* = 0.
        sigma = [[F(2), F(0)], [F(0), F(1)]]
        a2, b2, rho, risk = oracle_shrinkage([(F(1), sigma)], sigma, F(1))
        self.assertEqual((b2, rho, risk), (0, 0, 0))
        self.assertGreater(a2, 0)
        # Sigma = mu I but S random: alpha2 = 0, so rho* = 1 and risk* = 0.
        eye = scaled_identity(2, F(2))
        pert = [[F(1), F(0)], [F(0), F(-1)]]
        law = [
            (F(1, 2), [[eye[i][j] + pert[i][j] for j in range(2)] for i in range(2)]),
            (F(1, 2), [[eye[i][j] - pert[i][j] for j in range(2)] for i in range(2)]),
        ]
        a2, b2, rho, risk = oracle_shrinkage(law, eye, F(2))
        self.assertEqual((a2, rho, risk), (0, 1, 0))
        # Both zero: undefined.
        with self.assertRaises(ValueError):
            oracle_shrinkage([(F(1), eye)], eye, F(2))

    def test_biased_estimator_rejected_and_formula_fails(self) -> None:
        """Negative control: for a biased S the decomposition no longer holds."""
        sigma = [[F(1), F(0)], [F(0), F(1)]]
        biased_s = [[F(2), F(0)], [F(0), F(2)]]
        with self.assertRaises(ValueError):
            oracle_shrinkage([(F(1), biased_s)], sigma, F(1))
        mu, rho = F(3), F(1, 2)
        alpha2 = frobenius_sq(mat_sub(scaled_identity(2, mu), sigma))
        beta2 = frobenius_sq(mat_sub(biased_s, sigma))
        actual = shrinkage_risk([(F(1), biased_s)], sigma, mu, rho)
        self.assertNotEqual(actual, (1 - rho) ** 2 * beta2 + rho**2 * alpha2)

    def test_random_finite_laws(self) -> None:
        rng = random.Random(4)
        for _ in range(40):
            dim = rng.randint(1, 3)
            k = rng.randint(2, 5)
            mats = [
                [[F(rng.randint(-4, 4)) for _ in range(dim)] for _ in range(dim)] for _ in range(k)
            ]
            w = [rng.randint(1, 5) for _ in range(k)]
            tot = sum(w)
            law = [(F(wi, tot), m) for wi, m in zip(w, mats)]
            sigma = expected_matrix(law)
            mu = F(rng.randint(-3, 3))
            try:
                _, _, rho_star, risk_star = oracle_shrinkage(law, sigma, mu)
            except ValueError:
                continue
            self.assertEqual(shrinkage_risk(law, sigma, mu, rho_star), risk_star)
            for r in (F(-1), F(0), F(1, 2), F(2)):
                self.assertGreaterEqual(shrinkage_risk(law, sigma, mu, r), risk_star)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            iid_sample_covariance_law(POINTS, PROBS, 1)
        with self.assertRaises(ValueError):
            iid_sample_covariance_law(POINTS, [F(1, 2), F(1, 4), F(1, 2)], 2)
        with self.assertRaises(ValueError):
            iid_sample_covariance_law([(F(0),), (F(1), F(2))], [F(1, 2), F(1, 2)], 2)
        with self.assertRaises(ValueError):
            expected_matrix([(F(1, 2), [[F(1)]])])
        with self.assertRaises(ValueError):
            shrinkage_risk([(F(1), [[F(1), F(0)]])], [[F(1), F(0)]], F(0), F(0))


class ConditioningTests(unittest.TestCase):
    def test_condition_number_contracts_diagonal_matrix(self) -> None:
        """Independent oracle: eigenvalues of rho*mu*I + (1-rho)*diag(l) are affine images."""
        rng = random.Random(8)
        for _ in range(100):
            eig = sorted(F(rng.randint(1, 30)) for _ in range(rng.randint(2, 5)))
            lmin, lmax = eig[0], eig[-1]
            if lmin == lmax:
                continue
            mu = F(rng.randint(int(lmin), int(lmax)))
            rho = F(rng.randint(1, 19), 20)
            shrunk = [rho * mu + (1 - rho) * e for e in eig]
            self.assertEqual(
                shrunk_condition_number(lmin, lmax, mu, rho), max(shrunk) / min(shrunk)
            )
            self.assertLess(max(shrunk) / min(shrunk), lmax / lmin)

    def test_condition_validation_and_boundary(self) -> None:
        with self.assertRaises(ValueError):
            shrunk_condition_number(F(1), F(1), F(1), F(1, 2))
        with self.assertRaises(ValueError):
            shrunk_condition_number(F(1), F(2), F(1), F(0))
        with self.assertRaises(ValueError):
            shrunk_condition_number(F(1), F(2), F(3), F(1, 2))
        # mu = lmin gives a ratio still strictly below lmax/lmin.
        self.assertLess(shrunk_condition_number(F(1), F(4), F(1), F(1, 2)), F(4))

    def test_gram_rank_wall(self) -> None:
        rng = random.Random(6)
        for _ in range(60):
            n = rng.randint(1, 4)
            p = rng.randint(n + 1, n + 4)
            x = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(p)]
            self.assertLessEqual(gram_rank(x), n)
            self.assertLess(gram_rank(x), p)
        # n >= p can be full rank.
        self.assertEqual(gram_rank([[F(1), F(0)], [F(0), F(1)]]), 2)
        self.assertEqual(matrix_rank([[F(1), F(2)], [F(2), F(4)]]), 1)

    def test_mp_edge_ratio_and_ridge(self) -> None:
        s = [F(k, 20) for k in range(1, 20)]
        vals = [mp_edge_ratio(v) for v in s]
        self.assertTrue(all(v > 1 for v in vals))
        self.assertTrue(all(a < b for a, b in zip(vals, vals[1:])))
        for v, sv in zip(vals, s):
            self.assertGreater(v, 1 / (1 - sv) ** 2)
        with self.assertRaises(ValueError):
            mp_edge_ratio(F(1))
        with self.assertRaises(ValueError):
            mp_edge_ratio(F(0))
        self.assertEqual(ridge_ratio(F(2), F(0), F(1)), F(4))
        self.assertLess(ridge_ratio(F(2), F(3), F(1)), ridge_ratio(F(2), F(0), F(1)))
        for bad in ((F(0), F(1), F(1)), (F(1), F(-1), F(1)), (F(1), F(1), F(0))):
            with self.assertRaises(ValueError):
                ridge_ratio(*bad)


if __name__ == "__main__":
    unittest.main()
