"""Tests for solved.coding_bounds against brute-force enumeration of actual codes."""

from __future__ import annotations

import itertools
import random
import unittest
from fractions import Fraction

from solved.coding_bounds import (
    all_words,
    greedy_lexicode,
    hamming_ball,
    hamming_ball_volume,
    hamming_distance,
    max_code_size,
    min_distance,
    plotkin_binary_ceiling,
    singleton_ceiling,
    sphere_packing_and_gv_bounds,
)

# (q, n) pairs small enough for the exact maximum-clique oracle.
SMALL = [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (4, 2), (4, 3)]


class BallVolumeTests(unittest.TestCase):
    def test_volume_matches_enumeration_for_every_center_and_radius(self) -> None:
        for q, n in [(2, 4), (3, 3), (4, 2), (2, 1), (5, 2)]:
            words = all_words(q, n)
            for r in range(0, n + 3):
                vol = hamming_ball_volume(q, n, r)
                for c in words:
                    self.assertEqual(len(hamming_ball(c, q, r)), vol, (q, n, r, c))

    def test_boundary_radii(self) -> None:
        self.assertEqual(hamming_ball_volume(3, 4, 0), 1)
        self.assertEqual(hamming_ball_volume(3, 4, 4), 3**4)
        self.assertEqual(hamming_ball_volume(3, 4, 9), 3**4)  # radius beyond n saturates
        self.assertEqual(hamming_ball_volume(2, 0, 0), 1)
        self.assertEqual(hamming_ball_volume(2, 7, 1), 8)

    def test_distance_axioms_random(self) -> None:
        rng = random.Random(20261206)
        for _ in range(300):
            n = rng.randint(0, 8)
            u, v, w = (tuple(rng.randrange(3) for _ in range(n)) for _ in range(3))
            self.assertEqual(hamming_distance(u, v), hamming_distance(v, u))
            self.assertLessEqual(
                hamming_distance(u, w), hamming_distance(u, v) + hamming_distance(v, w)
            )
            self.assertEqual(hamming_distance(u, u), 0)


class BoundsAgainstBruteForceTests(unittest.TestCase):
    def test_all_bounds_hold_for_exact_maximum_code_size(self) -> None:
        for q, n in SMALL:
            for d in range(1, n + 1):
                a = max_code_size(q, n, d)
                self.assertLessEqual(a, singleton_ceiling(q, n, d), (q, n, d))
                gv_lb, ham_ub = sphere_packing_and_gv_bounds(q, n, d)
                self.assertLessEqual(a, ham_ub, (q, n, d))
                self.assertGreaterEqual(a, gv_lb, (q, n, d))
                if q == 2 and 2 * d > n:
                    self.assertLessEqual(a, plotkin_binary_ceiling(n, d), (q, n, d))

    def test_known_values_of_a_q_n_d(self) -> None:
        self.assertEqual(max_code_size(2, 5, 3), 4)
        self.assertEqual(max_code_size(2, 5, 2), 16)
        self.assertEqual(max_code_size(3, 3, 2), 9)
        self.assertEqual(max_code_size(4, 3, 3), 4)
        self.assertEqual(max_code_size(2, 4, 4), 2)

    def test_gv_greedy_code_is_maximal_and_meets_the_bound(self) -> None:
        for q, n in SMALL + [(2, 6), (3, 4)]:
            words = all_words(q, n)
            for d in range(1, n + 1):
                code = greedy_lexicode(q, n, d)
                md = min_distance(code)
                self.assertTrue(md is None or md >= d)
                # maximality: every word is within distance d-1 of some codeword
                for w in words:
                    self.assertTrue(any(hamming_distance(w, c) <= d - 1 for c in code))
                vol = hamming_ball_volume(q, n, d - 1)
                self.assertGreaterEqual(len(code) * vol, q**n, (q, n, d))

    def test_singleton_via_truncation_is_injective_on_codes(self) -> None:
        for q, n in [(2, 4), (3, 3)]:
            for d in range(1, n + 1):
                code = greedy_lexicode(q, n, d)
                trunc = {c[: n - d + 1] for c in code}
                self.assertEqual(len(trunc), len(code))

    def test_hamming_packing_balls_are_disjoint(self) -> None:
        for q, n, d in [(2, 5, 3), (3, 3, 3), (2, 6, 5)]:
            t = (d - 1) // 2
            code = greedy_lexicode(q, n, d)
            seen: set = set()
            for c in code:
                ball = set(hamming_ball(c, q, t))
                self.assertFalse(seen & ball)
                seen |= ball
            self.assertLessEqual(len(seen), q**n)

    def test_unique_decoding_radius(self) -> None:
        for q, n, d in [(2, 5, 3), (2, 6, 4), (3, 3, 2)]:
            code = greedy_lexicode(q, n, d)
            t = (d - 1) // 2
            for y in all_words(q, n):
                near = [c for c in code if hamming_distance(y, c) <= t]
                self.assertLessEqual(len(near), 1)


class TightnessTests(unittest.TestCase):
    def test_hamming_74_code_attains_sphere_packing(self) -> None:
        # [7,4,3] Hamming code via parity-check columns = binary expansions of 1..7.
        cols = list(range(1, 8))
        code = [
            w
            for w in all_words(2, 7)
            if all(sum(w[i] * ((cols[i] >> b) & 1) for i in range(7)) % 2 == 0 for b in range(3))
        ]
        self.assertEqual(len(code), 16)
        self.assertEqual(min_distance(code), 3)
        _, ham_ub = sphere_packing_and_gv_bounds(2, 7, 3)
        self.assertEqual(ham_ub, 16)
        self.assertEqual(len(code), ham_ub)  # perfect code: equality in the Hamming bound

    def test_simplex_code_attains_plotkin(self) -> None:
        # [7,3,4] simplex code: 8 words, 2d/(2d-n) = 8/1 = 8.
        gens = [(1, 0, 0, 1, 1, 0, 1), (0, 1, 0, 1, 0, 1, 1), (0, 0, 1, 0, 1, 1, 1)]
        code = sorted(
            {
                tuple(sum(c * g[i] for c, g in zip(coef, gens, strict=True)) % 2 for i in range(7))
                for coef in itertools.product((0, 1), repeat=3)
            }
        )
        self.assertEqual(len(code), 8)
        self.assertEqual(min_distance(code), 4)
        self.assertEqual(plotkin_binary_ceiling(7, 4), Fraction(8, 1))

    def test_singleton_attained_by_trivial_mds_codes(self) -> None:
        # repetition code (d = n) and full space (d = 1) are MDS.
        for q, n in [(2, 4), (3, 3)]:
            self.assertEqual(max_code_size(q, n, n), singleton_ceiling(q, n, n))
            self.assertEqual(max_code_size(q, n, 1), singleton_ceiling(q, n, 1))

    def test_slack_cases(self) -> None:
        # bounds are not always attained
        self.assertLess(max_code_size(2, 5, 3), singleton_ceiling(2, 5, 3))
        self.assertLess(max_code_size(2, 5, 3), sphere_packing_and_gv_bounds(2, 5, 3)[1])


class ValidationTests(unittest.TestCase):
    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            singleton_ceiling(1, 5, 2)
        with self.assertRaises(ValueError):
            singleton_ceiling(2, 5, 6)
        with self.assertRaises(ValueError):
            plotkin_binary_ceiling(6, 3)
        with self.assertRaises(ValueError):
            hamming_ball_volume(1, 4, 1)
        with self.assertRaises(ValueError):
            hamming_ball_volume(2, 4, -1)
        with self.assertRaises(ValueError):
            sphere_packing_and_gv_bounds(2, 5, 0)
        with self.assertRaises(ValueError):
            hamming_distance((0,), (0, 1))
        with self.assertRaises(ValueError):
            min_distance([(0, 1), (0, 1)])
        with self.assertRaises(ValueError):
            max_code_size(2, 3, 0)


if __name__ == "__main__":
    unittest.main()
