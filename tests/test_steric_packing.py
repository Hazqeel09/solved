"""Tests for steric packing, clash repair, Lennard-Jones minimum, and Rankin ceilings."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import sympy

from solved.steric_packing import (
    clash_free_rg_floor,
    clash_free_rg_floor_from_sq,
    clash_repair_min_sq_disp,
    excluded_volume_radius_floor,
    lennard_jones_from_u,
    lennard_jones_potential,
    lennard_jones_r_min,
    min_pairwise_dist_sq,
    radius_of_gyration_sq,
    rankin_packing_ceiling,
    simplex_gram,
    spherical_cosine_ceiling,
)


class StericPackingTests(unittest.TestCase):
    def test_clash_free_rg_identity_and_floor(self) -> None:
        # Regular tetrahedron vertices in R^3: all pairwise distances = 2 * sqrt(2), sq = 8
        pts = [
            [Fraction(1), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(-1), Fraction(-1)],
            [Fraction(-1), Fraction(1), Fraction(-1)],
            [Fraction(-1), Fraction(-1), Fraction(1)],
        ]
        rg_c, rg_p = radius_of_gyration_sq(pts)
        self.assertEqual(rg_c, rg_p)
        self.assertEqual(rg_c, Fraction(3))
        # Exact attainment: ((4 - 1) / (2 * 4)) * 8 = 3
        self.assertEqual(clash_free_rg_floor(4, Fraction(1)) * 8, rg_c)

        # Collinear chain with spacing >= 2 strictly exceeds the regular-simplex floor
        chain = [[Fraction(2 * i), Fraction(0), Fraction(0)] for i in range(5)]
        rg_c2, rg_p2 = radius_of_gyration_sq(chain)
        self.assertEqual(rg_c2, rg_p2)
        self.assertGreaterEqual(rg_c2, clash_free_rg_floor(5, Fraction(2)))

    def test_excluded_volume_and_lennard_jones(self) -> None:
        # 27 unit balls in R^3 require enclosing center radius >= 1 * (27^(1/3) - 1) = 2
        self.assertAlmostEqual(excluded_volume_radius_floor(27, 3, 1.0), 2.0, places=12)
        eps = Fraction(3, 2)
        sigma = Fraction(2)
        self.assertEqual(lennard_jones_potential(eps, sigma, sigma), Fraction(0))
        self.assertGreater(lennard_jones_potential(eps, sigma, Fraction(3, 2)), Fraction(0))
        self.assertGreaterEqual(lennard_jones_potential(eps, sigma, Fraction(5, 2)), -eps)
        r_star = lennard_jones_r_min(2.0)
        u = (2.0 / r_star) ** 6
        self.assertAlmostEqual(4.0 * 1.5 * (u * u - u), -1.5, places=12)

    def test_clash_repair_and_rankin_bounds(self) -> None:
        delta = Fraction(3, 5)
        self.assertEqual(clash_repair_min_sq_disp(delta), Fraction(9, 50))
        # Symmetric half-overlap move attains exact delta^2 / 2
        move = delta / 2
        self.assertEqual(move * move + move * move, clash_repair_min_sq_disp(delta))
        # Asymmetric move strictly exceeds
        self.assertGreater(delta * delta + Fraction(0), clash_repair_min_sq_disp(delta))

        # Regular tetrahedron unit vectors have pairwise inner product = -1/3 -> Rankin bound = 4
        self.assertEqual(rankin_packing_ceiling(Fraction(1, 3)), Fraction(4))
        # On sphere radius R=2 with separation d_min=2: cosine <= 1 - 4/8 = 1/2 (60 degrees)
        self.assertEqual(spherical_cosine_ceiling(Fraction(2), Fraction(2)), Fraction(1, 2))
        self.assertAlmostEqual(math.acos(0.5), math.pi / 3.0, places=12)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            radius_of_gyration_sq([])
        with self.assertRaises(ValueError):
            clash_free_rg_floor(0, Fraction(1))
        with self.assertRaises(ValueError):
            lennard_jones_potential(Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            clash_repair_min_sq_disp(Fraction(0))
        with self.assertRaises(ValueError):
            rankin_packing_ceiling(Fraction(0))


class StericOracleTests(unittest.TestCase):
    """Independent oracles: enumeration, sampling with fixed seeds, and exact solving."""

    def test_rg_floor_holds_for_random_clash_free_clouds_and_is_attained_by_simplex(self) -> None:
        rng = random.Random(1206)
        for _ in range(60):
            n = rng.randint(2, 7)
            pts = [[Fraction(rng.randint(-6, 6)) for _ in range(3)] for _ in range(n)]
            if len({tuple(p) for p in pts}) < n:
                continue  # coincident points: d_min = 0 and the floor is trivial
            d_sq = min_pairwise_dist_sq(pts)
            rg_c, rg_p = radius_of_gyration_sq(pts)
            self.assertEqual(rg_c, rg_p)  # centroid and pairwise definitions agree exactly
            self.assertGreaterEqual(rg_c, clash_free_rg_floor_from_sq(n, d_sq))
        # standard basis vectors of Q^n: d_min^2 = 2 and R_g^2 = (n - 1)/n = floor (attained)
        for n in range(1, 8):
            basis = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
            rg_c, _ = radius_of_gyration_sq(basis)
            self.assertEqual(rg_c, Fraction(n - 1, n))
            self.assertEqual(rg_c, clash_free_rg_floor_from_sq(n, Fraction(2)))
        # single point: floor is 0 and attained; a stretched chain is strictly above the floor
        self.assertEqual(radius_of_gyration_sq([[Fraction(3), Fraction(4)]])[0], 0)
        chain = [[Fraction(i)] for i in range(4)]
        self.assertGreater(
            radius_of_gyration_sq(chain)[0],
            clash_free_rg_floor_from_sq(4, min_pairwise_dist_sq(chain)),
        )

    def test_excluded_volume_bound_against_packings(self) -> None:
        # d = 1: the maximum number of centres in [-R, R] with spacing >= 2 r is floor(R/r) + 1
        for r, big_r in (
            (Fraction(1), Fraction(5)),
            (Fraction(2), Fraction(5)),
            (Fraction(1, 2), Fraction(3)),
        ):
            max_n = int(big_r / r) + 1  # explicit packing r*(-k), ..., spacing 2 r
            centres = [-big_r + 2 * r * i for i in range(max_n)]
            self.assertTrue(all(abs(c) <= big_r for c in centres))
            self.assertGreaterEqual(excluded_volume_radius_floor(max_n, 1, float(r)), 0.0)
            self.assertLessEqual(
                excluded_volume_radius_floor(max_n, 1, float(r)), float(big_r) + 1e-12
            )
            # one more ball would not fit: the floor exceeds R
            self.assertGreater(
                excluded_volume_radius_floor(max_n + 1, 1, float(r)), float(big_r) - 1e-12
            )
        # d = 2: random sequential packing inside a disc obeys N r^2 <= (R + r)^2
        rng = random.Random(77)
        r, big_r = 1.0, 6.0
        centres: list[tuple[float, float]] = []
        for _ in range(4000):
            x, y = rng.uniform(-big_r, big_r), rng.uniform(-big_r, big_r)
            if x * x + y * y <= big_r * big_r and all(
                (x - a) ** 2 + (y - b) ** 2 >= (2 * r) ** 2 for a, b in centres
            ):
                centres.append((x, y))
        self.assertGreater(len(centres), 10)
        self.assertLessEqual(len(centres) * r**2, (big_r + r) ** 2)
        self.assertLessEqual(excluded_volume_radius_floor(len(centres), 2, r), big_r)
        # hexagonal 7-disc cluster: needs R = 2 r, bound sqrt(7) - 1 < 2 (slack)
        self.assertLess(excluded_volume_radius_floor(7, 2, 1.0), 2.0)

    def test_lennard_jones_minimum_by_exact_scan_and_solving(self) -> None:
        eps, sigma = Fraction(3, 2), Fraction(2)
        grid = [sigma * Fraction(k, 200) for k in range(40, 1001)]  # 0.2 sigma .. 5 sigma
        values = {r: lennard_jones_potential(eps, sigma, r) for r in grid}
        self.assertTrue(all(v > -eps for v in values.values()))  # no rational r attains -eps
        r_best = min(values, key=lambda r: values[r])
        self.assertAlmostEqual(float(r_best / sigma), 2 ** (1 / 6), delta=0.01)
        self.assertEqual(lennard_jones_potential(eps, sigma, sigma), 0)
        for r, v in values.items():
            self.assertEqual(v > 0, r < sigma)
            self.assertEqual(v < 0, r > sigma)
        # exact: u = (sigma/r)^6 = 1/2 gives -eps; sympy finds the only positive root
        self.assertEqual(lennard_jones_from_u(eps, Fraction(1, 2)), -eps)
        r_sym = sympy.symbols("r", positive=True)
        sols = sympy.solve(sympy.Eq(4 * (1 / r_sym**12 - 1 / r_sym**6), -1), r_sym)
        self.assertEqual(sols, [2 ** sympy.Rational(1, 6)])

    def test_clash_repair_minimum_by_grid_search(self) -> None:
        # 1D: x1 - x2 = d_min - delta > 0; move y1 = x1 + s, y2 = x2 + t, need |y1 - y2| >= d_min
        d_min, delta = Fraction(2), Fraction(3, 5)
        x1, x2 = Fraction(0), -(d_min - delta)
        step = delta / 4
        grid = [step * k for k in range(-12, 13)]
        best = None
        for s in grid:
            for t in grid:
                if abs((x1 + s) - (x2 + t)) >= d_min:
                    cost = s * s + t * t
                    best = cost if best is None or cost < best else best
        self.assertEqual(best, clash_repair_min_sq_disp(delta))
        # a feasible but asymmetric repair costs strictly more
        self.assertGreater(delta * delta, clash_repair_min_sq_disp(delta))
        # 2D random feasible repairs never beat delta^2 / 2
        rng = random.Random(3)
        bound = float(clash_repair_min_sq_disp(delta))
        for _ in range(500):
            s = [rng.uniform(-1, 1) for _ in range(4)]
            y1 = (s[0], s[1])
            y2 = (-(float(d_min - delta)) + s[2], s[3])
            if math.dist(y1, y2) >= float(d_min):
                self.assertGreaterEqual(
                    s[0] ** 2 + s[1] ** 2 + s[2] ** 2 + s[3] ** 2, bound - 1e-12
                )

    def test_spherical_cosine_ceiling_and_rankin_simplex(self) -> None:
        # integer points on x^2 + y^2 = 25: ceiling holds exactly, equality at d = actual distance
        pts = [(x, y) for x in range(-5, 6) for y in range(-5, 6) if x * x + y * y == 25]
        self.assertEqual(len(pts), 12)
        radius = Fraction(5)
        for i, (x1, y1) in enumerate(pts):
            for x2, y2 in pts[i + 1 :]:
                d_sq = Fraction((x1 - x2) ** 2 + (y1 - y2) ** 2)
                cosine = Fraction(x1 * x2 + y1 * y2, 25)
                ceiling = 1 - d_sq / (2 * radius * radius)
                self.assertEqual(cosine, ceiling)  # identity for the actual separation
                self.assertLess(cosine, spherical_cosine_ceiling(radius, Fraction(1, 2)))
        # Rankin: M simplex vectors have inner products -1/(M-1): ceiling 1 + 1/alpha = M is attained
        for m in range(2, 9):
            gram = simplex_gram(m)
            self.assertEqual(sum(sum(row) for row in gram), 0)  # |sum e_i|^2 = 0
            self.assertEqual(rankin_packing_ceiling(Fraction(1, m - 1)), m)
            # an (m+1)-th vector with all inner products <= -1/(m-1) is impossible:
            # |sum of m + 1 unit vectors|^2 <= (m + 1)(1 - m * alpha) = (m + 1)(1 - m/(m-1)) < 0
            self.assertLess((m + 1) * (1 - m * Fraction(1, m - 1)), 0)
        # pairwise inner products exactly -alpha with M below the ceiling are consistent (slack)
        self.assertLess(3, rankin_packing_ceiling(Fraction(1, 3)))

    def test_additional_validation(self) -> None:
        with self.assertRaises(ValueError):
            clash_free_rg_floor_from_sq(0, Fraction(1))
        with self.assertRaises(ValueError):
            clash_free_rg_floor_from_sq(2, Fraction(-1))
        with self.assertRaises(ValueError):
            min_pairwise_dist_sq([[Fraction(0)]])
        with self.assertRaises(ValueError):
            min_pairwise_dist_sq([[Fraction(0)], [Fraction(0), Fraction(1)]])
        with self.assertRaises(ValueError):
            lennard_jones_from_u(Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            simplex_gram(1)
        with self.assertRaises(ValueError):
            radius_of_gyration_sq([[Fraction(0)], [Fraction(0), Fraction(1)]])
        with self.assertRaises(ValueError):
            excluded_volume_radius_floor(3, 0, 1.0)
        with self.assertRaises(ValueError):
            spherical_cosine_ceiling(Fraction(0), Fraction(1))


if __name__ == "__main__":
    unittest.main()
