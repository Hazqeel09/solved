"""Tests for rigid marker constellation identifiability and epipolar ghost barriers."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction

from solved.marker_epipolar import (
    altitude_orientation_safe,
    band_size,
    expected_ghosts,
    expected_ghosts_averaged,
    min_edge_gap_identifiable,
    near_pair_count,
    no_ghost_probability,
    pairwise_edge_lengths,
    signed_orientation,
    third_view_reprojection_residual,
)


class MarkerEpipolarTests(unittest.TestCase):
    def test_constellation_gap_and_altitude_orientation(self) -> None:
        lengths = pairwise_edge_lengths([(0.0, 0.0, 0.0), (3.0, 0.0, 0.0), (0.0, 4.0, 0.0)])
        self.assertEqual(lengths, [3.0, 4.0, 5.0])

        gap, ok = min_edge_gap_identifiable([Fraction(3), Fraction(4), Fraction(5)], Fraction(1, 5))
        self.assertEqual(gap, Fraction(1))
        self.assertTrue(ok)  # 1 > 4 * (1/5) = 4/5
        _, ok_tie = min_edge_gap_identifiable(
            [Fraction(3), Fraction(4), Fraction(5)], Fraction(1, 4)
        )
        self.assertFalse(ok_tie)  # 1 <= 4 * (1/4) -> adversarial swap exists

        self.assertTrue(altitude_orientation_safe(Fraction(10), Fraction(4)))
        self.assertFalse(altitude_orientation_safe(Fraction(10), Fraction(5)))

    def test_third_view_reprojection(self) -> None:
        # Positive and negative depth offsets
        ex_pos, lb_pos = third_view_reprojection_residual(
            Fraction(600), Fraction(1, 5), Fraction(2), Fraction(1, 2)
        )
        self.assertEqual(ex_pos, lb_pos)
        self.assertEqual(ex_pos, Fraction(12))

        ex_neg, lb_neg = third_view_reprojection_residual(
            Fraction(600), Fraction(1, 5), Fraction(2), Fraction(-1, 2)
        )
        self.assertGreater(ex_neg, lb_neg)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            pairwise_edge_lengths([(0.0, 0.0, 0.0), (1.0, 0.0, 0.0)])
        with self.assertRaises(ValueError):
            min_edge_gap_identifiable([Fraction(5), Fraction(3)], Fraction(1))
        with self.assertRaises(ValueError):
            altitude_orientation_safe(Fraction(0), Fraction(1))
        with self.assertRaises(ValueError):
            expected_ghosts(1, 0, 1, 0)
        with self.assertRaises(ValueError):
            third_view_reprojection_residual(Fraction(100), Fraction(1), Fraction(2), Fraction(-2))


def _enumerate_ghosts(m: int, h: int, delta: int, row: int) -> tuple[Fraction, Fraction]:
    """Independent oracle: enumerate all H^m row configurations of m uniform independent targets.

    Returns (expected number of targets in the band, probability that no target is in the band).
    """
    total = 0
    none = 0
    count = 0
    for cfg in itertools.product(range(h), repeat=m):
        hits = sum(1 for y in cfg if abs(y - row) <= delta)
        total += hits
        none += hits == 0
        count += 1
    return Fraction(total, count), Fraction(none, count)


class EpipolarGhostExpectationTests(unittest.TestCase):
    def test_matches_exhaustive_enumeration(self) -> None:
        for h in (1, 2, 3, 5):
            for m in (1, 2, 3):
                for delta in (0, 1, 2, 6):
                    for row in range(h):
                        exp, none = _enumerate_ghosts(m, h, delta, row)
                        self.assertEqual(expected_ghosts(m, h, delta, row), exp)
                        self.assertEqual(no_ghost_probability(m, h, delta, row), none)

    def test_band_size_bruteforce_bounds_and_attainment(self) -> None:
        for h in range(1, 9):
            for delta in range(0, 11):
                for row in range(h):
                    brute = sum(1 for y in range(h) if abs(y - row) <= delta)
                    self.assertEqual(band_size(h, delta, row), brute)
                    self.assertLessEqual(brute, 2 * delta + 1)  # Lean: band_card_le
                    if delta <= row and row + delta < h:  # interior: Lean band_card_interior
                        self.assertEqual(brute, 2 * delta + 1)

    def test_averaged_expectation_and_pair_count(self) -> None:
        for h in range(1, 8):
            for delta in range(0, 10):
                brute = sum(1 for a in range(h) for b in range(h) if abs(a - b) <= delta)
                self.assertEqual(near_pair_count(h, delta), brute)
                self.assertLessEqual(brute, (2 * delta + 1) * h)  # Lean: sum bound
        # averaged expectation versus enumeration of m + 1 targets, target 0 as reference
        for h, m in ((3, 2), (4, 2), (2, 3)):
            for delta in (0, 1, 3):
                tot = 0
                cnt = 0
                for cfg in itertools.product(range(h), repeat=m + 1):
                    tot += sum(1 for y in cfg[1:] if abs(y - cfg[0]) <= delta)
                    cnt += 1
                self.assertEqual(expected_ghosts_averaged(m, h, delta), Fraction(tot, cnt))

    def test_union_bound_and_degenerate_cases(self) -> None:
        for m in range(0, 5):
            for delta in (0, 1):
                exp = expected_ghosts(m, 6, delta, 2)
                # P(some ghost) <= E[#ghosts] (Lean: some_ghost_le)
                self.assertLessEqual(1 - no_ghost_probability(m, 6, delta, 2), exp)
        self.assertEqual(expected_ghosts(0, 5, 1, 2), 0)
        self.assertEqual(expected_ghosts(3, 4, 10, 1), 3)  # band covers the whole image
        self.assertEqual(no_ghost_probability(3, 4, 10, 1), 0)
        self.assertEqual(near_pair_count(1, 0), 1)

    def test_monte_carlo_sanity_not_a_certificate(self) -> None:
        # Non-certificate sanity check (fixed seed): empirical mean near the exact value.
        rng = random.Random(7)
        h, m, delta, row = 40, 6, 2, 20
        n = 20000
        acc = sum(
            sum(1 for _ in range(m) if abs(rng.randrange(h) - row) <= delta) for _ in range(n)
        )
        self.assertAlmostEqual(acc / n, float(expected_ghosts(m, h, delta, row)), delta=0.05)

    def test_invalid_inputs(self) -> None:
        with self.assertRaises(ValueError):
            band_size(0, 1, 0)
        with self.assertRaises(ValueError):
            band_size(3, -1, 0)
        with self.assertRaises(ValueError):
            band_size(3, 1, 3)
        with self.assertRaises(ValueError):
            expected_ghosts(-1, 3, 1, 0)
        with self.assertRaises(ValueError):
            near_pair_count(0, 1)


class AltitudeModelTests(unittest.TestCase):
    def test_normal_only_model_versus_in_plane_noise(self) -> None:
        # Triangle (0,0), (1,0), (1/2,10): altitude h = 10 over the base, orientation cross = 10.
        p1, p2 = (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))
        p3 = (Fraction(1, 2), Fraction(10))
        h, eps = Fraction(10), Fraction(3, 5)
        self.assertLess(2 * eps, h)
        self.assertEqual(signed_orientation(p1, p2, p3), 10)
        # Normal-only perturbations (the modelled case): orientation stays positive (exhaustive
        # over the corner perturbations, which are the extremes of a linear function).
        for d1, d2, d3 in itertools.product((-eps, eps), repeat=3):
            q1, q2, q3 = (p1[0], p1[1] + d1), (p2[0], p2[1] + d2), (p3[0], p3[1] + d3)
            self.assertGreater(signed_orientation(q1, q2, q3), 0)
        # In-plane perturbations along the base (NOT modelled by the Lean theorem) flip orientation
        # although 2 eps < h: this is why the normal-only restriction is stated.
        q1, q2 = (p1[0] + eps, p1[1]), (p2[0] - eps, p2[1])
        self.assertEqual(signed_orientation(q1, q2, p3), -2)

    def test_edge_swap_scalar_witness_is_not_a_point_claim(self) -> None:
        # For edges sharing vertex 0 with |q_i - p_i| <= eps, the edge lengths |q0-q1|, |q0-q2|
        # move by at most 2 eps, but both cannot realize the extreme swap with an unmoved shared
        # vertex; we only check the scalar bound holds on random instances (fixed seed).
        rng = random.Random(3)
        eps = Fraction(1, 10)
        for _ in range(200):
            p = [(Fraction(rng.randint(0, 50)), Fraction(rng.randint(0, 50))) for _ in range(3)]
            q = [
                (
                    pt[0] + Fraction(rng.randint(-10, 10), 100),
                    pt[1] + Fraction(rng.randint(-10, 10), 100),
                )
                for pt in p
            ]
            for a, b in ((0, 1), (0, 2), (1, 2)):
                d0 = math.dist(p[a], p[b])
                d1 = math.dist(q[a], q[b])
                # Euclidean perturbation here is at most sqrt(2)/10 per point
                self.assertLessEqual(abs(d1 - d0), 2 * math.sqrt(2) * float(eps) + 1e-9)


if __name__ == "__main__":
    unittest.main()
