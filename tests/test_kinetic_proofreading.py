"""Exact and randomized unit tests for ``solved.kinetic_proofreading``.

Uses only Python stdlib ``unittest.TestCase`` (no external test runner required).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved import kinetic_proofreading as kp


class ReversibleOneStageTests(unittest.TestCase):
    def test_exact_master_equations_and_dimensionless_reduction(self):
        """Theorem 1: exact Fraction steady-state residuals are 0 and ratio matches kpr1_error."""
        rng = random.Random(701)
        for _ in range(40):
            s_conc = Fraction(rng.randint(1, 10), rng.randint(1, 5))
            k_on = Fraction(rng.randint(1, 12), rng.randint(1, 5))
            k_off = Fraction(rng.randint(1, 12), rng.randint(1, 5))
            m_p = Fraction(rng.randint(1, 12), rng.randint(1, 5))
            m_m = Fraction(rng.randint(1, 12), rng.randint(1, 5))
            d_p = Fraction(rng.randint(1, 12), rng.randint(1, 5))
            d_m = Fraction(rng.randint(1, 12), rng.randint(1, 5))
            v = Fraction(rng.randint(0, 12), rng.randint(1, 5))
            gamma = Fraction(rng.randint(2, 20), rng.randint(1, 3))

            r0, r1 = kp.kpr1_master_residuals(s_conc, k_on, k_off, m_p, m_m, d_p, d_m, v)
            self.assertEqual((r0, r1), (Fraction(0), Fraction(0)))

            _, c1_r = kp.kpr1_steady_state(s_conc, k_on, k_off, m_p, m_m, d_p, d_m, v)
            _, c1_w = kp.kpr1_steady_state(
                s_conc, k_on, gamma * k_off, m_p, m_m, gamma * d_p, d_m, v
            )
            a = (k_on * m_p * d_p) / (k_off * m_m * d_m)
            x = m_p / k_off
            y = d_p / m_m
            w = v / m_m
            self.assertEqual(c1_w / c1_r, kp.kpr1_error(gamma, a, x, y, w))

    def test_detailed_balance_rigidity_and_speed_monotonicity(self):
        """Theorems 2 & 3: a = 1, w = 0 gives exact 1/gamma; increasing w strictly increases error."""
        rng = random.Random(702)
        for _ in range(40):
            gamma = Fraction(rng.randint(3, 30), 2)
            x = Fraction(rng.randint(1, 20), rng.randint(1, 10))
            y = Fraction(rng.randint(1, 20), rng.randint(1, 10))
            w1 = Fraction(rng.randint(1, 10), rng.randint(1, 10))
            w2 = w1 + Fraction(rng.randint(1, 10), rng.randint(1, 10))
            self.assertEqual(kp.kpr1_error(gamma, 1, x, y, 0), Fraction(1) / gamma)
            self.assertGreater(kp.kpr1_error(gamma, 1, x, y, w1), Fraction(1) / gamma)
            a = Fraction(rng.randint(1, 50), rng.randint(1, 5))
            self.assertLess(
                kp.kpr1_error(gamma, a, x, y, 0),
                kp.kpr1_error(gamma, a, x, y, w1),
            )
            self.assertLess(
                kp.kpr1_error(gamma, a, x, y, w1),
                kp.kpr1_error(gamma, a, x, y, w2),
            )

    def test_exact_floor_sharpness_and_min_affinity(self):
        """Theorems 4, 5, 6: universal floor, sharpness as x -> 0+, and inverse minimum affinity."""
        rng = random.Random(703)
        for _ in range(100):
            gamma = math.exp(rng.uniform(0.2, 5.0))
            affinity = rng.uniform(0.1, 12.0)
            a = math.exp(affinity)
            x = math.exp(rng.uniform(-6.0, 4.0))
            y = math.exp(rng.uniform(-6.0, 4.0))
            w = math.exp(rng.uniform(-6.0, 4.0))

            eta_num = (a + y * (gamma + x)) * ((1.0 + x) * (y + w) + 1.0)
            eta_den = (a + y * (1.0 + x)) * ((gamma + x) * (gamma * y + w) + gamma)
            eta = eta_num / eta_den
            fl = kp.kpr1_exact_error_floor(gamma, affinity)
            self.assertGreater(eta, fl)
            self.assertGreater(fl, 1.0 / (gamma * gamma))
            self.assertGreater(fl, 1.0 / (gamma * a))

            if eta < 1.0 / gamma:
                f_min = kp.kpr1_min_cycle_affinity(gamma, eta)
                self.assertLess(f_min, affinity)

        # Sharpness as x -> 0+ at y* = sqrt(a / gamma)
        for gamma, affinity in [(5.0, 2.0), (100.0, 4.0), (100.0, 10.0)]:
            a = math.exp(affinity)
            y_star = math.sqrt(a / gamma)
            x = 1e-9
            eta_near = (
                (a + y_star * (gamma + x))
                * ((1.0 + x) * y_star + 1.0)
                / ((a + y_star * (1.0 + x)) * ((gamma + x) * gamma * y_star + gamma))
            )
            fl = kp.kpr1_exact_error_floor(gamma, affinity)
            self.assertAlmostEqual(eta_near, fl, delta=1e-7 * fl)

            # Inverse check: kpr1_exact_error_floor(gamma, F_min(gamma, eta)) == eta
            mid_eta = 0.5 * (fl + 1.0 / gamma)
            f_req = kp.kpr1_min_cycle_affinity(gamma, mid_eta)
            self.assertAlmostEqual(kp.kpr1_exact_error_floor(gamma, f_req), mid_eta, places=12)

        # Worked table checks from PROOF.md
        self.assertAlmostEqual(kp.kpr1_exact_error_floor(100.0, 4.0), 5.391354e-4, places=9)
        self.assertAlmostEqual(kp.kpr1_min_cycle_affinity(100.0, 1.1e-4), 10.6238, places=4)


class MultiStageCascadeTests(unittest.TestCase):
    def test_pareto_frontier_equal_allocation_and_universal_law(self):
        """Theorems 7, 8, 9, 10: Pareto frontier, strict equal-allocation optimality, and Y^(g-1)."""
        rng = random.Random(704)
        for stages in (1, 2, 3, 5, 8):
            for _ in range(25):
                gamma = Fraction(rng.randint(3, 40), 2)
                fs = [Fraction(rng.randint(1, 20), rng.randint(20, 40)) for _ in range(stages)]
                y_tot = kp.cascade_yield(fs)
                eta = kp.cascade_error(gamma, fs)
                pareto = kp.cascade_pareto_error_floor(float(gamma), float(y_tot), stages)
                univ = kp.universal_yield_error_floor(float(gamma), float(y_tot))

                self.assertGreaterEqual(float(eta), pareto - 1e-13)
                self.assertGreaterEqual(pareto, univ - 1e-13)
                if len(set(fs)) > 1:
                    self.assertGreater(float(eta), pareto)

                y_max_m, w_min_m = kp.cascade_yield_and_waste_bounds(
                    float(gamma), float(eta), stages
                )
                self.assertLessEqual(float(y_tot), y_max_m + 1e-12)
                self.assertGreaterEqual(1.0 / float(y_tot) - 1.0, w_min_m - 1e-11)

                y_max_u, w_min_u = kp.universal_yield_and_waste_bounds(float(gamma), float(eta))
                self.assertLessEqual(y_max_m, y_max_u + 1e-12)
                self.assertGreaterEqual(w_min_m, w_min_u - 1e-11)

        # Exact equal-allocation rational attainment
        fs_eq = [Fraction(1, 2)] * 4
        y_eq = kp.cascade_yield(fs_eq)
        self.assertEqual(y_eq, Fraction(1, 16))
        self.assertEqual(kp.cascade_error(10, fs_eq), Fraction(1, Fraction(11, 2) ** 4))
        self.assertAlmostEqual(
            float(kp.cascade_error(10, fs_eq)),
            kp.cascade_pareto_error_floor(10.0, 1.0 / 16.0, 4),
            places=14,
        )

        # Asymptotic convergence as M -> inf (relative error ~ gamma(gamma-1)(ln Y)^2 / (2M))
        univ = kp.universal_yield_error_floor(10.0, 0.5)
        self.assertAlmostEqual(
            kp.cascade_pareto_error_floor(10.0, 0.5, 100000), univ, delta=1e-3 * univ
        )


class ValidationEdgeCasesTests(unittest.TestCase):
    def test_invalid_inputs_raise_value_error(self):
        with self.assertRaises(ValueError):
            kp.kpr1_exact_error_floor(1.0, 2.0)
        with self.assertRaises(ValueError):
            kp.kpr1_exact_error_floor(5.0, -0.1)
        with self.assertRaises(ValueError):
            kp.kpr1_min_cycle_affinity(10.0, 0.01)  # == 1/gamma^2 impossible
        with self.assertRaises(ValueError):
            kp.kpr1_min_cycle_affinity(10.0, 0.005)  # < 1/gamma^2 impossible
        with self.assertRaises(ValueError):
            kp.cascade_yield([])
        with self.assertRaises(ValueError):
            kp.cascade_yield([Fraction(3, 2)])
        with self.assertRaises(ValueError):
            kp.cascade_error(1, [Fraction(1, 2)])
        with self.assertRaises(ValueError):
            kp.cascade_yield_and_waste_bounds(10.0, 0.01, 2)  # == 1/gamma^2


if __name__ == "__main__":
    unittest.main()
