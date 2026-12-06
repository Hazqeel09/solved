"""Tests for Morrison kinetics, pulse-plus-washout AUO, delayed suppression and dosing.

Independent oracles: exact rational bisection on the mass-action equation (Morrison), RK4
integration of the one-site ODE (AUO), exact repeated-dose recurrences (dosing), and direct
exact weighted sums (Langmuir Jensen gap).
"""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

from solved.kinetics_residence import (
    delayed_suppression_critical_delay_exact,
    infusion_dominance_exact,
    morrison_complex_float,
    morrison_root_bracket,
    morrison_wall_exact,
    periodic_dosing_max_interval,
    pulse_washout_auo,
)


def rk4_auo(ligand: float, kd: float, koff: float, duration: float, horizon: float) -> float:
    """Independent oracle: integrate theta' = kon L (1-theta) - koff theta by RK4, then the
    washout theta' = -koff theta, accumulating the area by Simpson-consistent RK on (theta, area)."""
    kon = koff / kd

    def step(theta: float, area: float, h: float, pulse: bool) -> tuple[float, float]:
        def f(th: float) -> float:
            return kon * ligand * (1 - th) - koff * th if pulse else -koff * th

        k1 = f(theta)
        k2 = f(theta + h * k1 / 2)
        k3 = f(theta + h * k2 / 2)
        k4 = f(theta + h * k3)
        new = theta + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        # area increment by Simpson on theta(t), theta(t+h/2) (from k-stage average), theta(t+h)
        mid = theta + h * (k1 + k2) / 4
        return new, area + h * (theta + 4 * mid + new) / 6

    theta, area = 0.0, 0.0
    n = 4000
    for _ in range(n):
        theta, area = step(theta, area, duration / n, True)
    m = 20000
    h = (horizon - duration) / m
    for _ in range(m):
        theta, area = step(theta, area, h, False)
    return area


class MorrisonTests(unittest.TestCase):
    def test_tight_binding_ic50_and_resolution_wall(self) -> None:
        e_tot, k1, k2 = Fraction(100), Fraction(1, 10), Fraction(1)
        wall = morrison_wall_exact(e_tot, k1, k2)
        self.assertEqual(wall.ic50_1, Fraction(501, 10))
        self.assertEqual(wall.relative_bias_1, Fraction(500))
        self.assertLess(wall.observed_ic50_ratio, wall.true_potency_ratio)
        self.assertLess(wall.observed_ic50_ratio, wall.resolution_wall_upper)
        # at I = IC50 the exact rational bracket of the root contains E/2
        lo, hi = morrison_root_bracket(e_tot, wall.ic50_1, k1, 80)
        self.assertLessEqual(lo, e_tot / 2)
        self.assertGreaterEqual(hi, e_tot / 2)

    def test_formula_agrees_with_bisection_and_is_unique(self) -> None:
        rng = random.Random(5)
        for _ in range(60):
            e = Fraction(rng.randint(1, 50), rng.randint(1, 5))
            i = Fraction(rng.randint(0, 50), rng.randint(1, 5))
            k = Fraction(rng.randint(1, 50), rng.randint(1, 20))
            lo, hi = morrison_root_bracket(e, i, k, 70)
            x = morrison_complex_float(float(e), float(i), float(k))
            self.assertLess(abs(x - float(lo)), 1e-9 * max(1.0, float(e)))
            self.assertLessEqual(lo, hi)
            # f is strictly decreasing on [0, min(E, I)] (f' = 2x - (E + I + K) < 0), so the root is
            # unique; check the sign pattern on a grid
            top = min(e, i)
            signs = [
                (
                    (e - top * Fraction(j, 20)) * (i - top * Fraction(j, 20))
                    - k * top * Fraction(j, 20)
                )
                > 0
                for j in range(21)
            ]
            self.assertEqual(signs, sorted(signs, reverse=True))

    def test_edges(self) -> None:
        self.assertEqual(morrison_complex_float(10.0, 0.0, 1.0), 0.0)
        lo, hi = morrison_root_bracket(Fraction(3), Fraction(0), Fraction(1))
        self.assertEqual((lo, hi), (0, 0))
        # I = K + E/2 gives x = E/2 exactly (Lean: morrison_resolution part 2)
        e, k = Fraction(8), Fraction(3)
        i = k + e / 2
        self.assertEqual((e - e / 2) * (i - e / 2), k * (e / 2))
        with self.assertRaises(ValueError):
            morrison_root_bracket(Fraction(0), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            morrison_wall_exact(Fraction(10), Fraction(5), Fraction(5))
        with self.assertRaises(ValueError):
            morrison_complex_float(1.0, 1.0, 0.0)


class ResidenceTests(unittest.TestCase):
    def test_closed_form_matches_ode_integration(self) -> None:
        # float sanity check against an independent RK4 integration, not a certificate
        for ligand, kd, koff, dur in [
            (4.0, 1.0, 0.5, 2.0),
            (0.3, 2.0, 2.0, 1.0),
            (10.0, 0.5, 0.1, 3.0),
        ]:
            rep = pulse_washout_auo(ligand, kd, koff, dur)
            horizon = dur + 60.0 / koff
            self.assertAlmostEqual(rep.auo_total, rk4_auo(ligand, kd, koff, dur, horizon), places=6)

    def test_sandwich_and_opposite_monotonicity(self) -> None:
        ligand, kd, duration = 4.0, 1.0, 2.0
        koffs = [0.01, 0.1, 0.5, 2.0, 10.0]
        reports = [pulse_washout_auo(ligand, kd, k, duration) for k in koffs]
        for k, rep in zip(koffs, reports, strict=True):
            rhs = (
                rep.theta_eq * duration + rep.theta_eq**2 * (-math.expm1(-rep.k_obs * duration)) / k
            )
            self.assertAlmostEqual(rep.auo_total, rhs, places=12)
            self.assertGreater(rep.auo_total, rep.auo_lower_eq)
            self.assertLess(rep.auo_total, rep.auo_upper_ceiling)
        for slow, fast in zip(reports[:-1], reports[1:], strict=True):
            self.assertLess(slow.peak_occ, fast.peak_occ)
            self.assertGreater(slow.auo_total, fast.auo_total)

    def test_invalid(self) -> None:
        with self.assertRaises(ValueError):
            pulse_washout_auo(1.0, 1.0, 0.0, 1.0)
        with self.assertRaises(ValueError):
            pulse_washout_auo(1.0, 0.0, 1.0, 1.0)


class DelayedSuppressionTests(unittest.TestCase):
    def test_critical_delay_matches_exact_scan(self) -> None:
        r, tp = Fraction(2), Fraction(5)
        for eps in (Fraction(1), Fraction(1, 2), Fraction(1, 5)):
            for delta in (Fraction(1), Fraction(4), Fraction(9)):
                wall = delayed_suppression_critical_delay_exact(tp, r, eps, delta)
                # brute force over a grid of start times: log reduction = integral of eps*r on [t0, tp]
                for k in range(0, 101):
                    t0 = tp * Fraction(k, 100)
                    log_red = eps * r * (tp - t0)
                    self.assertEqual(log_red >= delta, t0 <= wall)
                    if eps <= 1 and t0 > tp - delta / r:
                        self.assertLess(log_red, delta)

    def test_invalid(self) -> None:
        with self.assertRaises(ValueError):
            delayed_suppression_critical_delay_exact(
                Fraction(5), Fraction(2), Fraction(2), Fraction(1)
            )
        with self.assertRaises(ValueError):
            delayed_suppression_critical_delay_exact(
                Fraction(5), Fraction(0), Fraction(1), Fraction(1)
            )


class DosingTests(unittest.TestCase):
    def test_repeated_dose_recurrence_converges_to_closed_form(self) -> None:
        # exact decay factor r = exp(-ke tau) taken as a rational in (0, 1)
        for r in (Fraction(1, 2), Fraction(9, 10), Fraction(1, 10)):
            c0 = Fraction(4)
            trough = Fraction(0)
            for _ in range(400):
                peak = trough + c0
                trough = peak * r
            c_max = c0 / (1 - r)
            self.assertLess(abs(peak - c_max), Fraction(1, 10**12))
            self.assertEqual(c_max - c_max * r, c0)
            self.assertEqual(c_max / (c_max * r), 1 / r)

    def test_interval_ceiling_and_sandwich(self) -> None:
        ke, c_eff, c_tox = 0.25, 2.0, 10.0
        tau_max = periodic_dosing_max_interval(ke, c_eff, c_tox)
        self.assertAlmostEqual(tau_max, math.log(5.0) / 0.25, places=14)
        for tau in (1.0, tau_max, 10.0):
            c0 = 4.0
            c_max = c0 / (-math.expm1(-ke * tau))
            c_min = c_max * math.exp(-ke * tau)
            c_avg = c0 / (ke * tau)
            self.assertLess(c_min, c_avg)
            self.assertLess(c_avg, c_max)
        with self.assertRaises(ValueError):
            periodic_dosing_max_interval(0.1, 5.0, 5.0)

    def test_dosing_window_iff_by_dose_scan(self) -> None:
        # float scan over steady-state peaks (not a proof of the Lean iff): a dose keeping the
        # steady state within [C_eff, C_tox] exists iff tau <= ln(C_tox/C_eff)/k_e
        ke, c_eff, c_tox = 0.25, 2.0, 10.0
        tau_max = periodic_dosing_max_interval(ke, c_eff, c_tox)
        for tau in (0.5, 2.0, 5.0, tau_max - 0.1, tau_max + 0.1, 8.0, 20.0):
            decay = math.exp(-ke * tau)
            feasible = any(
                (cmax * decay >= c_eff) and cmax <= c_tox
                for cmax in (0.01 * k for k in range(1, 1001))
            )
            self.assertEqual(feasible, tau <= tau_max, msg=f"tau={tau}")


class InfusionTests(unittest.TestCase):
    def test_random_schedules_against_direct_occupancy(self) -> None:
        rng = random.Random(99)
        for _ in range(50):
            m = rng.randint(1, 5)
            raw = [rng.randint(0, 6) for _ in range(m)]
            if sum(raw) == 0:
                raw[0] = 1
            weights = [Fraction(x, sum(raw)) for x in raw]
            concs = [Fraction(rng.randint(0, 40), rng.randint(1, 4)) for _ in range(m)]
            kd = Fraction(rng.randint(1, 10), rng.randint(1, 4))
            res = infusion_dominance_exact(weights, concs, kd)
            cbar = sum(w * c for w, c in zip(weights, concs, strict=True))
            direct = cbar / (cbar + kd) - sum(
                w * c / (c + kd) for w, c in zip(weights, concs, strict=True)
            )
            self.assertEqual(res.exact_gap, direct)
            self.assertGreaterEqual(direct, res.variance_lower_bound)
            self.assertGreaterEqual(direct, 0)
            support = {c for w, c in zip(weights, concs, strict=True) if w > 0}
            self.assertEqual(direct == 0, len(support) == 1)

    def test_constant_schedule_and_invalid(self) -> None:
        const = infusion_dominance_exact(
            [Fraction(1, 3), Fraction(2, 3)], [Fraction(5), Fraction(5)], Fraction(2)
        )
        self.assertEqual(const.exact_gap, 0)
        with self.assertRaises(ValueError):
            infusion_dominance_exact([Fraction(1, 2)], [Fraction(1)], Fraction(1))
        with self.assertRaises(ValueError):
            infusion_dominance_exact([Fraction(1)], [Fraction(1)], Fraction(0))


if __name__ == "__main__":
    unittest.main()
