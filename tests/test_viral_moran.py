"""Tests for antiviral R0 clearance, SIR peak invariant, Michaelis-Menten AUC, and Moran fixation."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.viral_moran import (
    antiviral_critical_efficacy,
    dual_inhibitor_efficacy,
    michaelis_menten_auc,
    michaelis_menten_rk4,
    mm_superproportional_excess,
    moran_down,
    moran_fixation_by_linear_solve,
    moran_fixation_probability,
    moran_up,
    sir_peak_infected,
    sir_rk4,
)


class ViralMoranTests(unittest.TestCase):
    def test_antiviral_r0_clearance_and_dual_synergy(self) -> None:
        r0 = Fraction(5)
        eps_crit = antiviral_critical_efficacy(r0)
        self.assertEqual(eps_crit, Fraction(4, 5))
        self.assertLess((1 - Fraction(41, 50)) * r0, 1)
        self.assertGreater((1 - Fraction(39, 50)) * r0, 1)

        comb = dual_inhibitor_efficacy(Fraction(3, 5), Fraction(3, 5))
        self.assertEqual(comb, Fraction(21, 25))
        self.assertGreater(comb, eps_crit)
        self.assertLess((1 - comb) * r0, 1)

    def test_sir_peak_infected_exact(self) -> None:
        t0, i0, r0 = 100.0, 1.0, 4.0
        peak = sir_peak_infected(t0, i0, r0)
        t_star = t0 / r0
        # Verify invariant at T* recovers exact peak and every other T > 0 gives strictly smaller I
        invariant = t0 + i0 - t_star * math.log(t0)
        self.assertAlmostEqual(invariant - t_star + t_star * math.log(t_star), peak, places=12)
        for t in (5.0, 15.0, 24.0, 26.0, 50.0, 100.0):
            i_val = invariant - t + t_star * math.log(t)
            self.assertLess(i_val, peak)

    def test_michaelis_menten_superproportional_auc(self) -> None:
        vmax, km, c0, alpha = Fraction(10), Fraction(4), Fraction(6), Fraction(3)
        auc_1 = michaelis_menten_auc(vmax, km, c0)
        auc_a = michaelis_menten_auc(vmax, km, alpha * c0)
        excess = mm_superproportional_excess(vmax, c0, alpha)
        self.assertEqual(auc_a - alpha * auc_1, excess)
        self.assertGreater(excess, 0)

    def test_moran_fixation_exact_recurrence_and_beneficial_limit(self) -> None:
        # Neutral drift r = 1
        for i in range(6):
            self.assertEqual(moran_fixation_probability(Fraction(1), 5, i), Fraction(i, 5))

        # Beneficial mutant r = 3/2, N = 6: verify boundaries and exact interior recurrence
        r = Fraction(3, 2)
        n = 6
        self.assertEqual(moran_fixation_probability(r, n, 0), Fraction(0))
        self.assertEqual(moran_fixation_probability(r, n, n), Fraction(1))
        for i in range(1, n):
            lhs = moran_fixation_probability(r, n, i)
            rhs = (r / (r + 1)) * moran_fixation_probability(r, n, i + 1) + (
                Fraction(1, 1) / (r + 1)
            ) * moran_fixation_probability(r, n, i - 1)
            self.assertEqual(lhs, rhs)

        # Beneficial finite-size advantage > 1 - 1/r and strict monotonicity in N
        limit = 1 - Fraction(1, 1) / r
        prev = moran_fixation_probability(r, 1, 1)
        self.assertGreater(prev, limit)
        for pop in range(2, 12):
            cur = moran_fixation_probability(r, pop, 1)
            self.assertGreater(cur, limit)
            self.assertLess(cur, prev)
            prev = cur

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            antiviral_critical_efficacy(Fraction(0))
        with self.assertRaises(ValueError):
            dual_inhibitor_efficacy(Fraction(1), Fraction(1, 2))
        with self.assertRaises(ValueError):
            sir_peak_infected(0.0, 1.0, 2.0)
        with self.assertRaises(ValueError):
            mm_superproportional_excess(Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            moran_fixation_probability(Fraction(0), 5, 1)


class MoranChainTests(unittest.TestCase):
    def test_closed_form_equals_exact_solution_of_first_step_equations(self) -> None:
        for r in (Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(7)):
            for pop in (1, 2, 3, 5, 9, 14):
                solved = moran_fixation_by_linear_solve(r, pop)
                closed = [moran_fixation_probability(r, pop, i) for i in range(pop + 1)]
                self.assertEqual(solved, closed)

    def test_transition_probabilities(self) -> None:
        r, pop = Fraction(5, 2), 8
        for i in range(pop + 1):
            up, down = moran_up(r, pop, i), moran_down(r, pop, i)
            self.assertGreaterEqual(up, 0)
            self.assertGreaterEqual(down, 0)
            self.assertLessEqual(up + down, 1)
            if 0 < i < pop:
                self.assertEqual(up, r * down)  # drift ratio is the fitness r
                self.assertGreater(up + down, 0)
            else:
                self.assertEqual((up, down), (0, 0))  # absorbing states
        # neutral case: symmetric random walk
        self.assertEqual(moran_up(Fraction(1), 6, 2), moran_down(Fraction(1), 6, 2))

    def test_first_step_solution_is_unique_and_perturbations_fail(self) -> None:
        r, pop = Fraction(3, 2), 6
        sol = moran_fixation_by_linear_solve(r, pop)
        for k in range(1, pop):
            bad = list(sol)
            bad[k] += Fraction(1, 100)
            residual = max(
                abs(
                    bad[i]
                    - moran_up(r, pop, i) * bad[i + 1]
                    - moran_down(r, pop, i) * bad[i - 1]
                    - (1 - moran_up(r, pop, i) - moran_down(r, pop, i)) * bad[i]
                )
                for i in range(1, pop)
            )
            self.assertGreater(residual, 0)
        # exact first-step equations hold for the solution
        for i in range(1, pop):
            up, down = moran_up(r, pop, i), moran_down(r, pop, i)
            self.assertEqual(sol[i], up * sol[i + 1] + down * sol[i - 1] + (1 - up - down) * sol[i])

    def test_degenerate_populations_and_validation(self) -> None:
        self.assertEqual(moran_fixation_by_linear_solve(Fraction(2), 1), [0, 1])
        with self.assertRaises(ValueError):
            moran_fixation_by_linear_solve(Fraction(0), 4)
        with self.assertRaises(ValueError):
            moran_up(Fraction(1), 4, 5)
        with self.assertRaises(ValueError):
            moran_down(Fraction(-1), 4, 2)
        with self.assertRaises(ValueError):
            moran_fixation_by_linear_solve(Fraction(1), 0)

    def test_deleterious_mutants_fix_less_often_than_neutral(self) -> None:
        for pop in (3, 6, 10):
            neutral = moran_fixation_by_linear_solve(Fraction(1), pop)[1]
            self.assertLess(moran_fixation_by_linear_solve(Fraction(1, 2), pop)[1], neutral)
            self.assertGreater(moran_fixation_by_linear_solve(Fraction(2), pop)[1], neutral)


class OdeSanityTests(unittest.TestCase):
    """RK4 integrations: floating-point sanity checks, not certificates."""

    def test_sir_invariant_and_peak_ceiling(self) -> None:
        for beta, gamma, s0, i0 in ((0.02, 0.5, 100.0, 1.0), (0.01, 0.4, 80.0, 5.0)):
            traj = sir_rk4(beta, gamma, s0, i0, 0.01, 6000)
            r0 = beta * s0 / gamma
            invariant0 = s0 + i0 - (gamma / beta) * math.log(s0)
            for s, i in traj[::200]:
                self.assertAlmostEqual(s + i - (gamma / beta) * math.log(s), invariant0, places=7)
            ceiling = sir_peak_infected(s0, i0, r0)
            peak = max(i for _, i in traj)
            self.assertLessEqual(peak, ceiling + 1e-9)
            self.assertAlmostEqual(peak, ceiling, places=2)  # attained when R0 > 1
            s_at_peak = max(traj, key=lambda state: state[1])[0]
            self.assertAlmostEqual(s_at_peak, gamma / beta, delta=0.3)

    def test_sir_subcritical_peak_is_strictly_below_ceiling(self) -> None:
        beta, gamma, s0, i0 = 0.002, 0.5, 100.0, 5.0  # R0 = 0.4 < 1: I only decreases
        traj = sir_rk4(beta, gamma, s0, i0, 0.01, 3000)
        peak = max(i for _, i in traj)
        self.assertEqual(peak, i0)
        self.assertLess(peak, sir_peak_infected(s0, i0, beta * s0 / gamma) - 1.0)

    def test_michaelis_menten_exposure_matches_closed_form(self) -> None:
        vmax, km = 10.0, 4.0
        dt = 0.002
        aucs = {}
        for c0 in (6, 18):
            traj = michaelis_menten_rk4(vmax, km, float(c0), dt, 30000)
            trapezoid = dt * (sum(traj) - 0.5 * (traj[0] + traj[-1]))
            closed = float(michaelis_menten_auc(Fraction(10), Fraction(4), Fraction(c0)))
            self.assertAlmostEqual(trapezoid, closed, places=4)
            aucs[c0] = trapezoid
        excess = aucs[18] - 3.0 * aucs[6]
        self.assertAlmostEqual(
            excess,
            float(mm_superproportional_excess(Fraction(10), Fraction(6), Fraction(3))),
            places=3,
        )
        self.assertGreater(excess, 0.0)

    def test_ode_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            sir_rk4(0.0, 0.5, 10.0, 1.0, 0.1, 5)
        with self.assertRaises(ValueError):
            michaelis_menten_rk4(1.0, 1.0, 0.0, 0.1, 5)


if __name__ == "__main__":
    unittest.main()
