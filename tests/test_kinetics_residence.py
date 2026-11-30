"""Exact unit tests for tight-binding kinetics, residence time, and dosing horizons (Entry 25)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.kinetics_residence import (
    acute_timing_critical_delay_exact,
    infusion_dominance_exact,
    morrison_complex_float,
    morrison_wall_exact,
    periodic_dosing_max_interval,
    pulse_washout_auo,
)


class KineticsResidenceTests(unittest.TestCase):
    def test_morrison_tight_binding_ic50_and_resolution_wall(self) -> None:
        # Tight-binding regime: E_T = 100 nM, K1 = 0.1 nM, K2 = 1 nM (true 10x potency gap)
        e_tot = Fraction(100)
        k1 = Fraction(1, 10)
        k2 = Fraction(1)
        wall = morrison_wall_exact(e_tot, k1, k2)
        self.assertEqual(wall.ic50_1, Fraction(501, 10))
        self.assertEqual(wall.ic50_2, Fraction(51))
        self.assertEqual(wall.relative_bias_1, Fraction(500))
        self.assertEqual(wall.true_potency_ratio, Fraction(10))
        self.assertLess(wall.observed_ic50_ratio, wall.true_potency_ratio)
        self.assertLess(wall.observed_ic50_ratio, wall.resolution_wall_upper)
        # Resolution collapses from 10x to < 1.018x!
        self.assertLess(wall.observed_ic50_ratio, Fraction(102, 100))

        # Exact IC50 gives exact E_T / 2 complex concentration
        x_half = morrison_complex_float(float(e_tot), float(wall.ic50_1), float(k1))
        self.assertAlmostEqual(x_half, float(e_tot) / 2.0, places=12)
        # Zero inhibitor gives zero complex
        self.assertEqual(morrison_complex_float(10.0, 0.0, 1.0), 0.0)

    def test_residence_time_conservation_and_opposite_monotonicity(self) -> None:
        ligand, kd, duration = 4.0, 1.0, 2.0
        koffs = [0.01, 0.1, 0.5, 2.0, 10.0]
        reports = [pulse_washout_auo(ligand, kd, k, duration) for k in koffs]
        for k, rep in zip(koffs, reports, strict=True):
            # Exact conservation identity AUO_total = theta*T + theta^2*(1-exp(-kobs*T))/koff
            rhs = (
                rep.theta_eq * duration
                + (rep.theta_eq**2) * (-math.expm1(-rep.k_obs * duration)) / k
            )
            self.assertAlmostEqual(rep.auo_total, rhs, places=13)
            # Universal two-sided sandwich theta*T < AUO_total < (L/Kd)*T
            self.assertGreater(rep.auo_total, rep.auo_lower_eq)
            self.assertLess(rep.auo_total, rep.auo_upper_ceiling)

        # Faster k_off strictly increases in-pulse peak occupancy, yet strictly lowers total AUO
        for r_slow, r_fast in zip(reports[:-1], reports[1:], strict=True):
            self.assertLess(r_slow.peak_occ, r_fast.peak_occ)
            self.assertGreater(r_slow.auo_total, r_fast.auo_total)

    def test_acute_pathogen_timing_impossibility_horizon(self) -> None:
        t_peak = Fraction(5)
        r = Fraction(2)
        delta = Fraction(4)
        # Universal impossibility wall (eps = 1): t0 > T_p - Delta/r = 3
        t_wall = acute_timing_critical_delay_exact(t_peak, r, Fraction(1), delta)
        self.assertEqual(t_wall, Fraction(3))
        # Partial efficacy eps = 1/2 tightens critical delay to t0 <= 1
        t_half = acute_timing_critical_delay_exact(t_peak, r, Fraction(1, 2), delta)
        self.assertEqual(t_half, Fraction(1))

        # Check exact log-reduction formula
        for t0, eps in [(0.5, 0.5), (1.0, 0.5), (3.5, 1.0)]:
            v0 = 100.0
            v_untreat = v0 * math.exp(float(r) * float(t_peak))
            v_treat = v0 * math.exp(float(r) * t0 + float(r) * (1.0 - eps) * (float(t_peak) - t0))
            log_red = math.log(v_untreat / v_treat)
            self.assertAlmostEqual(log_red, eps * float(r) * (float(t_peak) - t0), places=13)
            if t0 > float(t_wall):
                self.assertLess(log_red, float(delta))

    def test_periodic_dosing_oscillation_and_log_mean_sandwich(self) -> None:
        ke, c_eff, c_tox = 0.25, 2.0, 10.0
        tau_max = periodic_dosing_max_interval(ke, c_eff, c_tox)
        self.assertAlmostEqual(tau_max, math.log(5.0) / 0.25, places=14)

        for tau in [1.0, tau_max, 10.0]:
            c0 = 4.0
            c_max = c0 / (-math.expm1(-ke * tau))
            c_min = c_max * math.exp(-ke * tau)
            c_avg = c0 / (ke * tau)
            self.assertAlmostEqual(c_max / c_min, math.exp(ke * tau), places=13)
            self.assertAlmostEqual(c_max - c_min, c0, places=13)
            self.assertLess(c_min, c_avg)
            self.assertLess(c_avg, c_max)

    def test_bolus_vs_infusion_exact_jensen_gap(self) -> None:
        kd = Fraction(2)
        weights = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
        concs = [Fraction(0), Fraction(2), Fraction(10)]
        res = infusion_dominance_exact(weights, concs, kd)
        self.assertEqual(res.mean_conc, Fraction(7, 2))
        self.assertEqual(res.infusion_occ - res.pulsatile_occ, res.exact_gap)
        self.assertGreater(res.exact_gap, 0)
        self.assertGreaterEqual(res.exact_gap, res.variance_lower_bound)
        self.assertGreater(res.variance_lower_bound, 0)

        # Constant concentration attains exact zero gap
        const = infusion_dominance_exact(
            [Fraction(1, 3), Fraction(2, 3)], [Fraction(5), Fraction(5)], kd
        )
        self.assertEqual(const.exact_gap, Fraction(0))
        self.assertEqual(const.infusion_occ, const.pulsatile_occ)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            morrison_wall_exact(Fraction(10), Fraction(5), Fraction(5))
        with self.assertRaises(ValueError):
            pulse_washout_auo(1.0, 1.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            periodic_dosing_max_interval(0.1, 5.0, 5.0)
        with self.assertRaises(ValueError):
            infusion_dominance_exact([Fraction(1, 2)], [Fraction(1)], Fraction(1))


if __name__ == "__main__":
    unittest.main()
