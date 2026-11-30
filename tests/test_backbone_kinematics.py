"""Edge-case and exact-oracle tests for discrete backbone kinematics."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.backbone_kinematics import (
    chain_reachability_exact,
    discrete_fenchel_turning_angle,
    three_bond_dihedral_span_exact,
    torsion_lever_arm_displacement,
    two_link_closure_cosine_exact,
)


class BackboneKinematicsTests(unittest.TestCase):
    def test_chain_reachability_closed_and_obstructed(self) -> None:
        # Equilateral 3-link chain can close
        c_ok = chain_reachability_exact([1, 1, 1])
        self.assertEqual(c_ok.r_min, Fraction(0))
        self.assertEqual(c_ok.r_max, Fraction(3))
        self.assertTrue(c_ok.closed_loop_possible)
        # Single long link obstructs loop closure
        c_bad = chain_reachability_exact([1, 1, 5])
        self.assertEqual(c_bad.r_min, Fraction(3))
        self.assertEqual(c_bad.r_max, Fraction(7))
        self.assertFalse(c_bad.closed_loop_possible)
        # Exact boundary where max bond == half perimeter
        c_eq = chain_reachability_exact([2, 3, 5])
        self.assertEqual(c_eq.r_min, Fraction(0))
        self.assertTrue(c_eq.closed_loop_possible)

    def test_two_link_cosine_closure(self) -> None:
        ok, cos_t = two_link_closure_cosine_exact(3, 4, 5)
        self.assertTrue(ok)
        self.assertEqual(cos_t, Fraction(0))
        ok_min, cos_min = two_link_closure_cosine_exact(3, 4, 1)
        self.assertTrue(ok_min)
        self.assertEqual(cos_min, Fraction(1))
        ok_max, cos_max = two_link_closure_cosine_exact(3, 4, 7)
        self.assertTrue(ok_max)
        self.assertEqual(cos_max, Fraction(-1))
        bad_lo, cos_bad_lo = two_link_closure_cosine_exact(3, 4, Fraction(1, 2))
        self.assertFalse(bad_lo)
        self.assertGreater(cos_bad_lo, 1)
        bad_hi, cos_bad_hi = two_link_closure_cosine_exact(3, 4, 8)
        self.assertFalse(bad_hi)
        self.assertLess(cos_bad_hi, -1)

    def test_three_bond_dihedral_span_pythagorean(self) -> None:
        # Rational angles: (cos, sin) = (3/5, 4/5) and (5/13, 12/13)
        a_val, b_val, r_cis_sq, r_trans_sq = three_bond_dihedral_span_exact(
            5, 2, 13, Fraction(3, 5), Fraction(4, 5), Fraction(5, 13), Fraction(12, 13)
        )
        self.assertGreater(b_val, 0)
        self.assertEqual(r_cis_sq, a_val - b_val)
        self.assertEqual(r_trans_sq, a_val + b_val)
        # Check explicit cis (phi=0) and trans (phi=pi) 3D vector sums:
        # v1 = (-4, 0, 3), v2 = (0, 0, 2), v3_cis = (12, 0, 5), v3_trans = (-12, 0, 5)
        self.assertEqual(r_cis_sq, Fraction((12 - 4) ** 2 + (3 + 2 + 5) ** 2))
        self.assertEqual(r_trans_sq, Fraction((-12 - 4) ** 2 + (3 + 2 + 5) ** 2))

    def test_discrete_fenchel_closed_loops_in_2d_and_3d(self) -> None:
        # 2-gon (back and forth): exact equality 2*pi
        cl2, ang2 = discrete_fenchel_turning_angle([[1.0, 0.0, 0.0], [-1.0, 0.0, 0.0]])
        self.assertAlmostEqual(cl2, 0.0, places=12)
        self.assertAlmostEqual(ang2, 2.0 * math.pi, places=12)
        # Planar triangle: exact 2*pi
        cl3, ang3 = discrete_fenchel_turning_angle([[3.0, 0.0], [0.0, 4.0], [-3.0, -4.0]])
        self.assertAlmostEqual(cl3, 0.0, places=12)
        self.assertAlmostEqual(ang3, 2.0 * math.pi, places=12)
        # Non-planar 3D closed loop: strictly exceeds 2*pi
        loop_3d = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [-1.0, -1.0, -1.0]]
        cl4, ang4 = discrete_fenchel_turning_angle(loop_3d)
        self.assertAlmostEqual(cl4, 0.0, places=12)
        self.assertGreater(ang4, 2.0 * math.pi)

    def test_torsion_lever_arm_displacement(self) -> None:
        exact0, lin0 = torsion_lever_arm_displacement(5.0, 0.0)
        self.assertEqual(exact0, 0.0)
        self.assertEqual(lin0, 0.0)
        for phi in (-math.pi, -0.5, 0.1, 1.2, math.pi):
            exact, lin = torsion_lever_arm_displacement(7.5, phi)
            self.assertLessEqual(exact, lin + 1e-12)
        exact_pi, lin_pi = torsion_lever_arm_displacement(3.0, math.pi)
        self.assertAlmostEqual(exact_pi, 6.0, places=12)
        self.assertAlmostEqual(lin_pi, 3.0 * math.pi, places=12)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            chain_reachability_exact([])
        with self.assertRaises(ValueError):
            chain_reachability_exact([1, 0])
        with self.assertRaises(ValueError):
            two_link_closure_cosine_exact(0, 1, 1)
        with self.assertRaises(ValueError):
            three_bond_dihedral_span_exact(1, 1, 1, 1, 1, 1, 0)
        with self.assertRaises(ValueError):
            discrete_fenchel_turning_angle([[1.0, 0.0]])
        with self.assertRaises(ValueError):
            torsion_lever_arm_displacement(-1.0, 0.5)


if __name__ == "__main__":
    unittest.main()
