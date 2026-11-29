"""Tests for results/equilibrium-hopfield-barrier and solved/hopfield_barrier.py."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.hopfield_barrier import (
    equilibrium_window_feasible,
    fold_capacity,
    min_single_species_valency,
    multi_hopfield_witness,
    multi_response,
    occupancy_separation_ceiling,
    poly_response,
    semilog_derivative,
    superselectivity,
    tanh_separation_ceiling,
    therapeutic_window_log_odds,
)


class EquilibriumHopfieldBarrierTests(unittest.TestCase):
    def test_1d_pointwise_sharpness_and_superselectivity_random(self) -> None:
        rng = random.Random(20261129)
        for n in (1, 2, 3, 5, 7):
            for _ in range(35):
                beta = [Fraction(rng.randint(0, 12), rng.randint(1, 4)) for _ in range(n + 1)]
                if all(b == 0 for b in beta):
                    beta[0] = Fraction(1)
                alpha = [b * Fraction(rng.randint(0, 10), 10) for b in beta]
                x = Fraction(rng.randint(1, 20), rng.randint(1, 10))
                r = poly_response(alpha, beta, x)
                sd = semilog_derivative(alpha, beta, x)
                self.assertTrue(Fraction(0) <= r <= Fraction(1))
                self.assertLessEqual(abs(sd), n * r * (1 - r))
                self.assertLessEqual(abs(sd), Fraction(n, 4))
                if r > 0:
                    sel = superselectivity(alpha, beta, x)
                    self.assertLessEqual(sel + n * r, n)

    def test_hill_function_attains_exact_pointwise_and_finite_fold_equality(self) -> None:
        for n in (1, 2, 3, 4, 6):
            alpha = [Fraction(0)] * n + [Fraction(3, 2)]
            beta = [Fraction(5, 4)] + [Fraction(0)] * (n - 1) + [Fraction(3, 2)]
            for x in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(7, 2)):
                r = poly_response(alpha, beta, x)
                sd = semilog_derivative(alpha, beta, x)
                self.assertEqual(sd, n * r * (1 - r))
                self.assertEqual(superselectivity(alpha, beta, x), n * (1 - r))
            x1, x2 = Fraction(2, 5), Fraction(7, 3)
            r1 = poly_response(alpha, beta, x1)
            r2 = poly_response(alpha, beta, x2)
            self.assertEqual(r2 * (1 - r1), ((x2 / x1) ** n) * r1 * (1 - r2))

    def test_multi_species_odds_ratio_separation_and_witness_attainment(self) -> None:
        rng = random.Random(777)
        for caps in ([1], [3], [2, 2], [1, 2, 1], [0, 0]):
            m = len(caps)
            for _ in range(25):
                x = [Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(m)]
                xp = [Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(m)]
                beta = {}
                alpha = {}
                for idx in itertools.product(*(range(c + 1) for c in caps)):
                    b = Fraction(rng.randint(0, 8), rng.randint(1, 3))
                    a = b * Fraction(rng.randint(0, 6), 6)
                    beta[idx] = b
                    alpha[idx] = a
                if all(v == 0 for v in beta.values()):
                    beta[tuple(0 for _ in caps)] = Fraction(1)
                r1 = multi_response(caps, alpha, beta, x)
                r2 = multi_response(caps, alpha, beta, xp)
                cap_val = fold_capacity(caps, x, xp)
                self.assertGreaterEqual(cap_val, 1)
                self.assertLessEqual(r2 * (1 - r1), cap_val * r1 * (1 - r2))
                self.assertLessEqual(r1 * (1 - r2), cap_val * r2 * (1 - r1))
                sep_ceil = occupancy_separation_ceiling(caps, x, xp)
                tanh_ceil = tanh_separation_ceiling(caps, x, xp)
                self.assertTrue(math.isclose(sep_ceil, tanh_ceil, rel_tol=0.0, abs_tol=1e-12))
                self.assertLessEqual(abs(float(r2 - r1)), sep_ceil + 1e-12)

                w_alpha, w_beta = multi_hopfield_witness(caps, x, xp)
                w_r1 = float(multi_response(caps, w_alpha, w_beta, x))
                w_r2 = float(multi_response(caps, w_alpha, w_beta, xp))
                self.assertTrue(
                    math.isclose(
                        w_r2 * (1.0 - w_r1),
                        float(cap_val) * w_r1 * (1.0 - w_r2),
                        rel_tol=1e-9,
                        abs_tol=1e-12,
                    )
                )
                self.assertTrue(math.isclose(w_r2 - w_r1, sep_ceil, rel_tol=1e-9, abs_tol=1e-12))

    def test_therapeutic_window_valency_and_worked_tables(self) -> None:
        self.assertEqual(min_single_species_valency(2, Fraction(4, 5), Fraction(1, 10)), 6)
        self.assertEqual(min_single_species_valency(3, Fraction(4, 5), Fraction(1, 10)), 4)
        self.assertEqual(min_single_species_valency(5, Fraction(4, 5), Fraction(1, 10)), 3)
        self.assertEqual(min_single_species_valency(10, Fraction(4, 5), Fraction(1, 10)), 2)
        self.assertEqual(min_single_species_valency(2, Fraction(9, 10), Fraction(1, 20)), 8)
        self.assertEqual(min_single_species_valency(3, Fraction(9, 10), Fraction(1, 20)), 5)
        self.assertEqual(min_single_species_valency(5, Fraction(9, 10), Fraction(1, 20)), 4)
        self.assertEqual(min_single_species_valency(10, Fraction(9, 10), Fraction(1, 20)), 3)

        self.assertTrue(
            math.isclose(occupancy_separation_ceiling([2], [1], [3]), 0.5, abs_tol=1e-12)
        )
        self.assertTrue(
            math.isclose(occupancy_separation_ceiling([4], [1], [3]), 0.8, abs_tol=1e-12)
        )
        self.assertEqual(round(occupancy_separation_ceiling([3], [1], [3]), 4), 0.6772)

        self.assertTrue(
            math.isclose(
                therapeutic_window_log_odds(Fraction(4, 5), Fraction(1, 10)),
                math.log(36.0),
                abs_tol=1e-12,
            )
        )
        self.assertFalse(
            equilibrium_window_feasible([3], [1], [3], Fraction(4, 5), Fraction(1, 10))
        )
        self.assertTrue(equilibrium_window_feasible([4], [1], [3], Fraction(4, 5), Fraction(1, 10)))
        self.assertTrue(
            equilibrium_window_feasible([2, 2], [1, 1], [3, 3], Fraction(4, 5), Fraction(1, 10))
        )
        self.assertTrue(
            equilibrium_window_feasible([2, 2], [1, 4], [3, 1], Fraction(4, 5), Fraction(1, 10))
        )
        self.assertEqual(fold_capacity([2, 2], [1, 4], [3, 1]), Fraction(144))
        self.assertEqual(round(occupancy_separation_ceiling([2, 2], [1, 4], [3, 1]), 4), 0.8462)

    def test_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            poly_response([2], [1], 1)
        with self.assertRaises(ValueError):
            poly_response([1], [1], 0)
        with self.assertRaises(ValueError):
            min_single_species_valency(1, Fraction(4, 5), Fraction(1, 10))
        with self.assertRaises(ValueError):
            min_single_species_valency(3, Fraction(1, 10), Fraction(4, 5))
        with self.assertRaises(ValueError):
            fold_capacity([-1], [1], [2])


if __name__ == "__main__":
    unittest.main()
