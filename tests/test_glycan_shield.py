"""Tests for the hard-sphere accessibility geometry (probe locus, caps, union bound, clefts).

Oracles: exact squared-distance admissibility versus a brute-force scan of probe positions on a
rational grid; numerical quadrature and a Fibonacci-lattice point count for cap solid angles
(floating point sanity checks, labelled as such); exact integer counting for the union bound.
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from mpmath import mpf

from solved.glycan_shield import (
    cap_members,
    cap_solid_angle_closed_form,
    cap_solid_angle_quadrature,
    cleft_probe_accessible,
    fibonacci_sphere,
    glycan_cone_solid_angle,
    probe_admissible,
    probe_area_inflation_factor,
    residual_unshielded_area_floor,
    sq_dist,
    union_bound_floor,
    unshielded_count,
)

F = Fraction


class ProbeLocusTests(unittest.TestCase):
    def test_area_ratio_matches_sphere_areas(self) -> None:
        # ratio of 4 pi (R + r)^2 to 4 pi R^2, with pi cancelled exactly
        for big_r, r in [(F(2), F(1)), (F(3, 2), F(7, 10)), (F(1), F(1, 100))]:
            self.assertEqual(probe_area_inflation_factor(big_r, r), (big_r + r) ** 2 / big_r**2)
            self.assertGreater(probe_area_inflation_factor(big_r, r), 1)
        self.assertEqual(probe_area_inflation_factor(F(2), F(1)), F(9, 4))

    def test_admissible_iff_center_outside_inflated_ball_by_grid(self) -> None:
        atom = ((F(0), F(0)), F(2))
        r = F(1)
        for x in range(-8, 9):
            for y in range(-8, 9):
                c = (F(x, 2), F(y, 2))
                outside = sq_dist(c, atom[0]) >= (atom[1] + r) ** 2
                self.assertEqual(probe_admissible(c, [atom], r), outside)

    def test_touching_is_admissible_overlap_is_not(self) -> None:
        atom = ((F(0), F(0), F(0)), F(1))
        self.assertTrue(probe_admissible((F(3), F(0), F(0)), [atom], F(2)))  # distance = R + r
        self.assertFalse(probe_admissible((F(299, 100), F(0), F(0)), [atom], F(2)))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            probe_area_inflation_factor(F(0), F(1))
        with self.assertRaises(ValueError):
            probe_admissible((F(0),), [((F(0),), F(1))], F(0))
        with self.assertRaises(ValueError):
            probe_admissible((F(0),), [((F(0),), F(-1))], F(1))
        with self.assertRaises(ValueError):
            sq_dist((F(0),), (F(0), F(1)))


class CapTests(unittest.TestCase):
    def test_closed_form_vs_quadrature(self) -> None:
        for a in (0.0, 0.1, 1.0, math.pi / 2, 2.5, math.pi):
            q = cap_solid_angle_quadrature(a)
            self.assertLess(abs(q - mpf(cap_solid_angle_closed_form(a))), mpf(10) ** -12)

    def test_hemisphere_monotone_and_range(self) -> None:
        omega, frac = glycan_cone_solid_angle(math.pi / 2)
        self.assertAlmostEqual(frac, 0.5, places=12)
        self.assertAlmostEqual(omega, 2 * math.pi, places=12)
        angles = [0.05 * k for k in range(1, 62)]
        vals = [glycan_cone_solid_angle(a)[0] for a in angles]
        self.assertTrue(all(0 < v < 4 * math.pi for v in vals))
        self.assertTrue(all(u < w for u, w in zip(vals, vals[1:], strict=False)))

    def test_fibonacci_count_matches_fraction(self) -> None:
        # floating-point sanity check: the point-count fraction approaches (1 - cos a)/2
        pts = fibonacci_sphere(20000)
        for a in (0.4, 1.0, math.pi / 2, 2.2):
            got = len(cap_members(pts, (0.0, 0.0, 1.0), a)) / len(pts)
            self.assertLess(abs(got - 0.5 * (1 - math.cos(a))), 2e-3)

    def test_validation(self) -> None:
        for bad in (0.0, math.pi, -1.0):
            with self.assertRaises(ValueError):
                glycan_cone_solid_angle(bad)
        with self.assertRaises(ValueError):
            cap_solid_angle_closed_form(4.0)
        with self.assertRaises(ValueError):
            cap_members(fibonacci_sphere(5), (0.0, 0.0, 2.0), 1.0)
        with self.assertRaises(ValueError):
            fibonacci_sphere(0)


class UnionBoundTests(unittest.TestCase):
    def test_union_bound_random_caps(self) -> None:
        rng = random.Random(8)
        pts = fibonacci_sphere(3000)
        slack = 0
        for _ in range(60):
            k = rng.randint(1, 6)
            shields = []
            for _ in range(k):
                z = rng.uniform(-1, 1)
                phi = rng.uniform(0, 2 * math.pi)
                s = math.sqrt(1 - z * z)
                shields.append(
                    cap_members(
                        pts, (s * math.cos(phi), s * math.sin(phi), z), rng.uniform(0.1, 1.2)
                    )
                )
            free = unshielded_count(len(pts), shields)
            floor = union_bound_floor(len(pts), shields)
            self.assertGreaterEqual(free, floor)
            slack += free > floor
        self.assertGreater(slack, 0)  # overlapping caps make the bound strict

    def test_equality_for_disjoint_caps(self) -> None:
        pts = fibonacci_sphere(2000)
        north = cap_members(pts, (0.0, 0.0, 1.0), 0.6)
        south = cap_members(pts, (0.0, 0.0, -1.0), 0.6)
        self.assertEqual(north & south, set())
        self.assertEqual(
            unshielded_count(len(pts), [north, south]), union_bound_floor(len(pts), [north, south])
        )

    def test_identical_caps_are_far_from_the_bound(self) -> None:
        pts = fibonacci_sphere(1000)
        cap = cap_members(pts, (0.0, 0.0, 1.0), 1.0)
        self.assertGreater(
            unshielded_count(len(pts), [cap, cap]), union_bound_floor(len(pts), [cap, cap])
        )

    def test_area_floor_helper_and_validation(self) -> None:
        self.assertEqual(residual_unshielded_area_floor(F(100), [F(20), F(35)]), F(45))
        self.assertEqual(residual_unshielded_area_floor(F(10), []), F(10))
        self.assertEqual(
            residual_unshielded_area_floor(F(10), [F(8), F(8)]), F(-6)
        )  # vacuous floor
        with self.assertRaises(ValueError):
            residual_unshielded_area_floor(F(10), [F(-1)])
        with self.assertRaises(ValueError):
            residual_unshielded_area_floor(F(0), [])


class CleftTests(unittest.TestCase):
    def brute_force_fit(self, d: int, r1: Fraction, r2: Fraction, r: Fraction) -> bool:
        """Scan probe centers on the segment (0,0)-(3d/5, 4d/5) at spacing 1/20 of its length."""
        a1 = (F(0), F(0))
        a2 = (F(3 * d, 5), F(4 * d, 5))
        n = 20 * d
        atoms = [(a1, r1), (a2, r2)]
        for i in range(n + 1):
            t = F(i, n)
            c = (a2[0] * t, a2[1] * t)
            if probe_admissible(c, atoms, r):
                return True
        return False

    def test_cleft_formula_matches_scan(self) -> None:
        cases = 0
        for d in (5, 10):
            for r1 in (F(1), F(3, 2), F(2)):
                for r2 in (F(1), F(5, 2)):
                    for r in (F(1, 2), F(1), F(3, 2)):
                        self.assertEqual(
                            cleft_probe_accessible(F(d), r1, r2, r),
                            self.brute_force_fit(d, r1, r2, r),
                        )
                        cases += 1
        self.assertEqual(cases, 36)

    def test_boundary_equality(self) -> None:
        self.assertTrue(cleft_probe_accessible(F(10), F(2), F(3), F(5, 2)))
        self.assertFalse(cleft_probe_accessible(F(9), F(2), F(3), F(5, 2)))
        self.assertFalse(cleft_probe_accessible(F(1000 * 10 - 1, 1000), F(2), F(3), F(5, 2)))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            cleft_probe_accessible(F(5), F(0), F(1), F(1))
        with self.assertRaises(ValueError):
            cleft_probe_accessible(F(-1), F(1), F(1), F(1))


if __name__ == "__main__":
    unittest.main()
