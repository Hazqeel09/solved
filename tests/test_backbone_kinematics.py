"""Edge-case and exact-oracle tests for discrete backbone kinematics."""

from __future__ import annotations

import math
import random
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


class IndependentOracleTests(unittest.TestCase):
    def test_reachability_interval_against_planar_angle_search(self) -> None:
        # Independent oracle: enumerate planar configurations on an angle grid and compute the
        # end-to-end distance from coordinates (finite sanity evidence, float).
        rng = random.Random(8)
        for _ in range(8):
            lengths = [rng.randint(1, 9) for _ in range(3)]
            cert = chain_reachability_exact(lengths)
            grid = [2 * math.pi * k / 24 for k in range(24)]
            seen = []
            for a2 in grid:
                for a3 in grid:
                    angles = [0.0, a2, a3]
                    x = sum(b * math.cos(a) for b, a in zip(lengths, angles, strict=True))
                    y = sum(b * math.sin(a) for b, a in zip(lengths, angles, strict=True))
                    seen.append(math.hypot(x, y))
            self.assertGreaterEqual(min(seen) + 1e-9, float(cert.r_min))
            self.assertLessEqual(max(seen), float(cert.r_max) + 1e-9)
            # both extremes are attained by collinear configurations (angles 0 or pi)
            self.assertAlmostEqual(max(seen), float(cert.r_max), places=9)
            if cert.r_min > 0:
                # lower endpoint attained on the grid (collinear config with the longest bond
                # opposed to the rest; global sign flips do not change the distance)
                self.assertAlmostEqual(min(seen), float(cert.r_min), places=9)

    def test_endpoint_attainment_collinear_integer_chains(self) -> None:
        for lengths in ([5, 1, 2], [3, 3], [1, 1, 1, 1], [10, 2, 3, 4]):
            cert = chain_reachability_exact(lengths)
            k = max(range(len(lengths)), key=lambda i: lengths[i])
            signs = [1 if i == k else -1 for i in range(len(lengths))]
            end = abs(sum(s * b for s, b in zip(signs, lengths, strict=True)))
            self.assertEqual(Fraction(end), abs(2 * cert.max_bond - cert.perimeter))
            if 2 * cert.max_bond >= cert.perimeter:
                self.assertEqual(Fraction(end), cert.r_min)
            self.assertEqual(Fraction(sum(lengths)), cert.r_max)

    def test_integer_chain_squared_norm_within_bounds(self) -> None:
        rng = random.Random(21)
        for _ in range(200):
            n = rng.randint(1, 5)
            vs = [[rng.randint(-6, 6) for _ in range(3)] for _ in range(n)]
            if any(all(c == 0 for c in v) for v in vs):
                continue
            norms = [math.sqrt(sum(c * c for c in v)) for v in vs]
            total = math.sqrt(sum(sum(v[i] for v in vs) ** 2 for i in range(3)))
            perim = sum(norms)
            self.assertLessEqual(total, perim + 1e-9)
            self.assertGreaterEqual(total + 1e-9, 2 * max(norms) - perim)

    def test_three_bond_formula_against_explicit_coordinates(self) -> None:
        # (3,4,5)-type rational angles; coordinates built from the stated frame, float oracle.
        b1, b2, b3 = Fraction(2), Fraction(3), Fraction(5, 2)
        c1, s1 = Fraction(3, 5), Fraction(4, 5)
        c2, s2 = Fraction(-5, 13), Fraction(12, 13)
        a_term, b_term, cis, trans = three_bond_dihedral_span_exact(b1, b2, b3, c1, s1, c2, s2)
        self.assertGreaterEqual(b_term, 0)
        for k in range(0, 25):
            phi = 2 * math.pi * k / 24
            v1 = (-float(b1 * s1), 0.0, float(b1 * c1))
            v2 = (0.0, 0.0, float(b2))
            v3 = (
                float(b3 * s2) * math.cos(phi),
                float(b3 * s2) * math.sin(phi),
                float(b3 * c2),
            )
            r_sq = sum((a + b + c) ** 2 for a, b, c in zip(v1, v2, v3, strict=True))
            self.assertAlmostEqual(r_sq, float(a_term) - float(b_term) * math.cos(phi), places=9)
            self.assertGreaterEqual(r_sq + 1e-9, float(cis))
            self.assertLessEqual(r_sq, float(trans) + 1e-9)
        self.assertLess(cis, trans)
        # degenerate: collinear turning angles make the dihedral irrelevant
        _, bb, lo, hi = three_bond_dihedral_span_exact(
            b1, b2, b3, Fraction(1), Fraction(0), Fraction(1), Fraction(0)
        )
        self.assertEqual(bb, 0)
        self.assertEqual((lo, hi), (hi, lo))

    def test_fenchel_random_closed_polygons(self) -> None:
        rng = random.Random(1929)
        for dim in (2, 3, 4):
            for _ in range(40):
                n = rng.randint(2, 7)
                steps = [[rng.uniform(-1, 1) for _ in range(dim)] for _ in range(n - 1)]
                last = [-sum(s[j] for s in steps) for j in range(dim)]
                steps.append(last)
                if any(math.sqrt(sum(c * c for c in s)) < 1e-3 for s in steps):
                    continue
                closure, total = discrete_fenchel_turning_angle(steps)
                self.assertLess(closure, 1e-9)
                # acos loses accuracy near +-1, so the float tolerance is 1e-6 (sanity check only)
                self.assertGreaterEqual(total, 2 * math.pi - 1e-6)

    def test_fenchel_equality_for_convex_planar_polygon_and_degenerate_two_gon(self) -> None:
        for n in (3, 4, 7):
            steps = [
                [math.cos(2 * math.pi * k / n), math.sin(2 * math.pi * k / n)] for k in range(n)
            ]
            _, total = discrete_fenchel_turning_angle(steps)
            self.assertAlmostEqual(total, 2 * math.pi, places=9)
        _, total2 = discrete_fenchel_turning_angle([[1.0, 0.0], [-1.0, 0.0]])
        self.assertAlmostEqual(total2, 2 * math.pi, places=9)

    def test_chord_displacement_against_explicit_rotation(self) -> None:
        r_perp = (3.0, 4.0, 0.0)
        e_orth = (0.0, 0.0, 5.0)  # orthogonal to r_perp, same norm
        for k in range(-12, 13):
            dphi = math.pi * k / 12
            moved = [
                math.cos(dphi) * a + math.sin(dphi) * b for a, b in zip(r_perp, e_orth, strict=True)
            ]
            chord = math.dist(moved, r_perp)
            exact, bound = torsion_lever_arm_displacement(5.0, dphi)
            self.assertAlmostEqual(chord, exact, places=9)
            self.assertLessEqual(chord, bound + 1e-12)
        self.assertEqual(torsion_lever_arm_displacement(0.0, 1.0), (0.0, 0.0))


if __name__ == "__main__":
    unittest.main()
