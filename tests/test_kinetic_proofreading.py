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


def _solve_linear(a: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact Gauss-Jordan solution of ``a x = b`` over the rationals."""
    n = len(a)
    rows = [row[:] + [rhs] for row, rhs in zip(a, b)]
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        scale = rows[col][col]
        rows[col] = [v / scale for v in rows[col]]
        for r in range(n):
            if r != col and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [u - f * v for u, v in zip(rows[r], rows[col])]
    return [rows[i][n] for i in range(n)]


def _one_stage_c1(s_conc, k_on, k_off, m_p, m_m, d_p, d_m, v) -> Fraction:
    """Steady-state C1 from the reaction list of the 1-stage scheme (S held fixed).

    Reactions: F->C0 (k_on S), C0->F (k_off), C0->C1 (m_p), C1->C0 (m_m), C1->F (d_p),
    F->C1 (d_m S), C1->P (v). The balance equations are assembled from this list, not from the
    closed forms used by the implementation.
    """
    # unknowns: [C0, C1]; "F" is the substrate reservoir with concentration s_conc.
    rate_c0 = {"F": k_on * s_conc, "C1": m_m}  # production of C0 from F (flux) and from C1
    loss_c0 = k_off + m_p
    rate_c1 = {"F": d_m * s_conc, "C0": m_p}
    loss_c1 = m_m + d_p + v
    # d C0/dt = rate_c0[F] + rate_c0[C1]*C1 - loss_c0*C0 = 0
    # d C1/dt = rate_c1[F] + rate_c1[C0]*C0 - loss_c1*C1 = 0
    a = [[loss_c0, -rate_c0["C1"]], [-rate_c1["C0"], loss_c1]]
    b = [rate_c0["F"], rate_c1["F"]]
    return _solve_linear(a, b)[1]


def _absorbing_pass_probability(kf: list[Fraction], kd: list[Fraction]) -> Fraction:
    """Probability to pass all checkpoints, from the absorbing continuous-time chain.

    Transient states 0..m-1 (checkpoints); from state j the chain jumps to j+1 (or to the
    absorbing PASS state when j = m-1) at rate kf[j] and to the absorbing DISCARD state at rate
    kd[j]. The absorption probability h solves the generator equations
    (kf + kd) h_j - kf h_{j+1} = 0 (with h_PASS = 1), assembled from the rates only.
    """
    m = len(kf)
    a = [[Fraction(0)] * m for _ in range(m)]
    b = [Fraction(0)] * m
    for j in range(m):
        a[j][j] = kf[j] + kd[j]
        if j + 1 < m:
            a[j][j + 1] = -kf[j]
        else:
            b[j] = kf[j]
    return _solve_linear(a, b)[0]


class IndependentOracleTests(unittest.TestCase):
    def test_one_stage_error_from_reaction_list_matches_dimensionless_formula(self):
        rng = random.Random(4711)
        for _ in range(60):
            s = Fraction(rng.randint(1, 9), rng.randint(1, 4))
            k_on, k_off, m_p, m_m, d_p, d_m = (
                Fraction(rng.randint(1, 12), rng.randint(1, 5)) for _ in range(6)
            )
            v = Fraction(rng.randint(0, 9), rng.randint(1, 5))
            gamma = Fraction(rng.randint(3, 40), 2)
            c1_r = _one_stage_c1(s, k_on, k_off, m_p, m_m, d_p, d_m, v)
            c1_w = _one_stage_c1(s, k_on, gamma * k_off, m_p, m_m, gamma * d_p, d_m, v)
            a = (k_on * m_p * d_p) / (k_off * m_m * d_m)
            a_w = (k_on * m_p * (gamma * d_p)) / ((gamma * k_off) * m_m * d_m)
            self.assertEqual(a, a_w)  # both substrates see the same cycle affinity
            eta = c1_w / c1_r
            self.assertEqual(eta, kp.kpr1_error(gamma, a, m_p / k_off, d_p / m_m, v / m_m))

    def test_one_stage_floor_never_violated_on_grid_and_approached(self):
        from mpmath import iv

        grid = [Fraction(1, 50), Fraction(1, 5), Fraction(1), Fraction(3), Fraction(20)]
        for gamma in (Fraction(2), Fraction(5), Fraction(37, 2)):
            for a in (Fraction(1), Fraction(3), Fraction(50), Fraction(10**4)):
                sg = iv.sqrt(iv.mpf(gamma.numerator) / gamma.denominator)
                sa = iv.sqrt(iv.mpf(a.numerator) / a.denominator)
                ag = a * gamma
                sag = iv.sqrt(iv.mpf(ag.numerator) / ag.denominator)
                g_iv = iv.mpf(gamma.numerator) / gamma.denominator
                floor = (1 / g_iv) * ((sa + sg) / (1 + sag)) ** 2
                for x in grid:
                    for y in grid:
                        for w in (Fraction(0), Fraction(1, 3), Fraction(4)):
                            eta = kp.kpr1_error(gamma, a, x, y, w)
                            eta_iv = iv.mpf(eta.numerator) / eta.denominator
                            self.assertGreaterEqual(eta_iv.b, floor.a)
                            if a > 1 or w > 0:
                                # strict: the whole enclosure of eta lies above that of the floor
                                self.assertGreater(eta_iv.a, floor.b)
        # Exact approach: gamma = 4, a = 9, y* = sqrt(a/gamma) = 3/2, floor = 25/196.
        floor_exact = Fraction(25, 196)
        previous = None
        for k in range(1, 8):
            eta = kp.kpr1_error(Fraction(4), Fraction(9), Fraction(1, 10**k), Fraction(3, 2), 0)
            self.assertGreater(eta, floor_exact)  # never below, approached from above
            previous = eta
        self.assertLess(previous - floor_exact, Fraction(1, 10**5))

    def test_floor_dominates_classical_limits_strictly(self):
        from mpmath import iv

        for gamma in (Fraction(3, 2), Fraction(4), Fraction(100)):
            for a in (Fraction(11, 10), Fraction(4), Fraction(10**3)):
                g = iv.mpf(gamma.numerator) / gamma.denominator
                aa = iv.mpf(a.numerator) / a.denominator
                floor = (1 / g) * ((iv.sqrt(aa) + iv.sqrt(g)) / (1 + iv.sqrt(aa * g))) ** 2
                self.assertGreater(floor.a, (1 / g**2).b)
                self.assertGreater(floor.a, (1 / (g * aa)).b)

    def test_cascade_factor_derived_from_absorbing_chain(self):
        rng = random.Random(1234)
        for stages in (1, 2, 3, 6):
            for _ in range(15):
                gamma = Fraction(rng.randint(3, 40), 2)
                kf = [Fraction(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(stages)]
                kd = [Fraction(rng.randint(0, 9), rng.randint(1, 4)) for _ in range(stages)]
                pass_r = _absorbing_pass_probability(kf, kd)
                pass_w = _absorbing_pass_probability(kf, [gamma * d for d in kd])
                f = [a / (a + d) for a, d in zip(kf, kd)]
                self.assertEqual(pass_r, kp.cascade_yield(f))
                self.assertEqual(pass_w / pass_r, kp.cascade_error(gamma, f))

    def test_cascade_law_is_conditional_on_the_modelling_assumption(self):
        """If the non-cognate forward rate also differs, the derived factor no longer applies."""
        kf, kd, gamma = [Fraction(2)], [Fraction(3)], Fraction(5)
        f = [kf[0] / (kf[0] + kd[0])]
        pass_r = _absorbing_pass_probability(kf, kd)
        pass_w = _absorbing_pass_probability([Fraction(1)], [gamma * kd[0]])
        self.assertNotEqual(pass_w / pass_r, kp.cascade_error(gamma, f))

    def test_two_stage_frontier_exhaustive_grid(self):
        from mpmath import iv

        gamma = Fraction(7)
        g = iv.mpf(7)
        grid = [Fraction(k, 12) for k in range(1, 13)]
        for f1 in grid:
            for f2 in grid:
                y = f1 * f2
                eta = kp.cascade_error(gamma, [f1, f2])
                frontier = 1 / (g - (g - 1) * iv.sqrt(iv.mpf(y.numerator) / y.denominator)) ** 2
                universal = iv.mpf(y.numerator) / y.denominator
                universal = iv.exp((g - 1) * iv.log(universal))
                eta_iv = iv.mpf(eta.numerator) / eta.denominator
                self.assertGreaterEqual(eta_iv.b, frontier.a)
                self.assertGreaterEqual(frontier.b, universal.a)
                if f1 == f2:
                    # equal allocation attains the frontier exactly (here sqrt(Y) = f1 is rational)
                    self.assertEqual(eta, 1 / (gamma - (gamma - 1) * f1) ** 2)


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
