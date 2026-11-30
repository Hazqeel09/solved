"""Edge-case and exact-oracle tests for Transition Path Theory & REMD barriers."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.transition_path import (
    cutset_conductance_exact,
    dirichlet_energy_exact,
    remd_gaussian_acceptance_ceiling,
    thomson_flow_energy_exact,
    verify_harmonic_committor_exact,
)


class TransitionPathTests(unittest.TestCase):
    def test_series_chain_exact_duality_and_pythagoras(self) -> None:
        # 3-state chain 0 --(c1=2)-- 1 --(c2=6)-- 2, A={0}, B={2}
        # Harmonic committor: 2(q1 - 0) + 6(q1 - 1) = 0 => q1 = 3/4
        # Exact reactive flux = (c1*c2)/(c1+c2) = 12/8 = 3/2
        c = [
            [0, 2, 0],
            [2, 0, 6],
            [0, 6, 0],
        ]
        q_star = [Fraction(0), Fraction(3, 4), Fraction(1)]
        self.assertEqual(verify_harmonic_committor_exact(c, q_star, [0], [2]), 0)
        e_star = dirichlet_energy_exact(c, q_star)
        self.assertEqual(e_star, Fraction(3, 2))
        # Perturbed potential satisfies exact Pythagorean excess
        q_alt = [Fraction(0), Fraction(1, 2), Fraction(1)]
        e_alt = dirichlet_energy_exact(c, q_alt)
        e_diff = dirichlet_energy_exact(c, [a - b for a, b in zip(q_alt, q_star)])
        self.assertEqual(e_alt, e_star + e_diff)
        self.assertGreater(e_alt, e_star)
        # Unit flow achieves exact Thomson equality
        flow = [
            [0, 1, 0],
            [-1, 0, 1],
            [0, -1, 0],
        ]
        flow_e, flux_lb = thomson_flow_energy_exact(c, flow, [0], [2])
        self.assertEqual(flow_e, Fraction(2, 3))
        self.assertEqual(flux_lb, e_star)
        # Cut-set upper bounds
        self.assertEqual(cutset_conductance_exact(c, [0]), Fraction(2))
        self.assertEqual(cutset_conductance_exact(c, [0, 1]), Fraction(6))
        self.assertLessEqual(e_star, cutset_conductance_exact(c, [0]))
        self.assertLessEqual(e_star, cutset_conductance_exact(c, [0, 1]))

    def test_parallel_diamond_network_strict_thomson_and_cut(self) -> None:
        # 4-state diamond: 0 connected to 1 (c=2) and 2 (c=2); 1,2 connected to 3 (c=4, c=1)
        # Harmonic: q1 = 4/6 = 2/3, q2 = 1/3; flux = 2*(2/3) + 2*(1/3) = 2
        c = [
            [0, 2, 2, 0],
            [2, 0, 0, 4],
            [2, 0, 0, 1],
            [0, 4, 1, 0],
        ]
        q_star = [Fraction(0), Fraction(2, 3), Fraction(1, 3), Fraction(1)]
        self.assertEqual(verify_harmonic_committor_exact(c, q_star, [0], [3]), 0)
        flux = dirichlet_energy_exact(c, q_star)
        self.assertEqual(flux, Fraction(2))
        # Suboptimal 50/50 split flow gives strict lower bound
        half = Fraction(1, 2)
        flow_sub = [
            [0, half, half, 0],
            [-half, 0, 0, half],
            [-half, 0, 0, half],
            [0, -half, -half, 0],
        ]
        _, lb_sub = thomson_flow_energy_exact(c, flow_sub, [0], [3])
        self.assertLess(lb_sub, flux)
        # Optimal reactive flow (2/3 via 1, 1/3 via 2) achieves exact flux
        f1, f2 = Fraction(2, 3), Fraction(1, 3)
        flow_opt = [
            [0, f1, f2, 0],
            [-f1, 0, 0, f1],
            [-f2, 0, 0, f2],
            [0, -f1, -f2, 0],
        ]
        _, lb_opt = thomson_flow_energy_exact(c, flow_opt, [0], [3])
        self.assertEqual(lb_opt, flux)
        # Cut upper bound
        self.assertLessEqual(flux, cutset_conductance_exact(c, [0]))

    def test_remd_acceptance_ceiling(self) -> None:
        # Zero temperature gap -> trivial ceiling 1
        self.assertAlmostEqual(remd_gaussian_acceptance_ceiling(0.0, 10.0, 4.0), 1.0, places=12)
        # Canonical equilibrium with constant heat capacity C_V = v/2 => delta_mu = delta_beta * (v/2)
        # Exponent = -delta_beta^2 * v / 4 + delta_beta^2 * v / 8 = -delta_beta^2 * v / 8
        db, v = 0.5, 16.0
        ceil = remd_gaussian_acceptance_ceiling(db, db * (v / 2.0), v)
        self.assertAlmostEqual(ceil, math.exp(-(db**2) * v / 8.0), places=12)
        self.assertLess(ceil, 1.0)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            dirichlet_energy_exact([[0, 1], [2, 0]], [0, 1])
        with self.assertRaises(ValueError):
            dirichlet_energy_exact([[0, -1], [-1, 0]], [0, 1])
        with self.assertRaises(ValueError):
            thomson_flow_energy_exact([[0, 1], [1, 0]], [[0, 1], [1, 0]], [0], [1])
        with self.assertRaises(ValueError):
            remd_gaussian_acceptance_ceiling(-0.1, 1.0, 1.0)


if __name__ == "__main__":
    unittest.main()
