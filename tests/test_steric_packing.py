"""Tests for steric packing, clash repair, Lennard-Jones minimum, and Rankin ceilings."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.steric_packing import (
    clash_free_rg_floor,
    clash_repair_min_sq_disp,
    excluded_volume_radius_floor,
    lennard_jones_potential,
    lennard_jones_r_min,
    radius_of_gyration_sq,
    rankin_packing_ceiling,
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


if __name__ == "__main__":
    unittest.main()
