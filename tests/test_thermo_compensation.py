"""Exact unit tests for enthalpy-entropy compensation and thermodynamic windows ."""

from __future__ import annotations

import random
import unittest
from fractions import Fraction

from solved.mpmath_scope import iv_workdps
from solved.thermo_compensation import (
    estimator_covariances_enumerated,
    gibbs_bogoliubov_eval,
    heat_capacity_window_eval,
    isoequilibrium_detuning_exact,
    ols_fit_exact,
    vant_hoff_eec_exact,
)


class ThermoCompensationTests(unittest.TestCase):
    def test_vant_hoff_spurious_eec_artifact(self) -> None:
        # Typical narrow biochemical temperature window: 288 K to 313 K
        temps = [
            Fraction(288),
            Fraction(293),
            Fraction(298),
            Fraction(303),
            Fraction(308),
            Fraction(313),
        ]
        res = vant_hoff_eec_exact(temps)
        self.assertLessEqual(res.s_x2, res.popoviciu_sx2_upper)
        self.assertGreaterEqual(res.rho_sq, res.spurious_rho_sq_floor)
        # Even on pure measurement noise, R^2 > 0.998!
        self.assertGreater(res.spurious_rho_sq_floor, Fraction(998, 1000))
        self.assertGreater(res.rho_sq, Fraction(999, 1000))

        # Two-point window attains Popoviciu variance upper bound exactly
        two_pt = vant_hoff_eec_exact([Fraction(300), Fraction(320)])
        self.assertEqual(two_pt.s_x2, two_pt.popoviciu_sx2_upper)
        self.assertGreaterEqual(two_pt.rho_sq, two_pt.spurious_rho_sq_floor)

    def test_heat_capacity_cold_and_hot_denaturation_envelopes(self) -> None:
        # float sanity check (re-evaluates the same closed form); the certificate is the interval test below
        dh_s, dcp, t_s = 12.0, 2.5, 300.0
        peak = heat_capacity_window_eval(dh_s, dcp, t_s, t_s)
        self.assertEqual(peak.dg_t, dh_s)
        self.assertEqual(peak.loss, 0.0)
        self.assertEqual(peak.lower_quad, 0.0)
        self.assertEqual(peak.upper_quad, 0.0)

        # Both cold (T < T_s) and hot (T > T_s) temperatures obey exact two-sided quadratic sandwich
        for temp in [200.0, 250.0, 290.0, 299.0, 301.0, 320.0, 380.0, 500.0]:
            env = heat_capacity_window_eval(dh_s, dcp, t_s, temp)
            self.assertLess(env.dg_t, dh_s)
            self.assertGreaterEqual(env.loss + 1e-12, env.lower_quad)
            self.assertLessEqual(env.loss, env.upper_quad + 1e-12)

    @iv_workdps(30)
    def test_heat_capacity_envelope_interval_certificate(self) -> None:
        # rigorous check with mpmath interval arithmetic (strict bounds for T != T_s)
        from mpmath import iv

        dcp, t_s = 2.5, 300.0
        for temp in [200.0, 250.0, 290.0, 299.0, 301.0, 320.0, 380.0, 500.0]:
            t, ts, c = iv.mpf(temp), iv.mpf(t_s), iv.mpf(dcp)
            loss = -(c * ((t - ts) - t * iv.log(t / ts)))
            lo = c / (2 * iv.mpf(max(temp, t_s))) * (t - ts) ** 2
            hi = c / (2 * iv.mpf(min(temp, t_s))) * (t - ts) ** 2
            self.assertLess(lo.b, loss.a)
            self.assertLess(loss.b, hi.a)

    def test_gibbs_bogoliubov_reorganization_and_jeffreys_dissipation(self) -> None:
        # float sanity check of identities that are proved in Lean
        h0 = [0.0, 1.5, 3.0, 4.5]
        dh = [0.2, -1.0, 0.8, -0.5]
        beta = 1.6
        rep = gibbs_bogoliubov_eval(h0, dh, beta)
        # Forward and reverse Gibbs-Bogoliubov identities
        self.assertAlmostEqual(rep.df, rep.avg0_dh - rep.kl_0_1 / beta, places=13)
        self.assertAlmostEqual(rep.df, rep.avg1_dh + rep.kl_1_0 / beta, places=13)
        # Two-sided Peierls-Bogoliubov sandwich
        self.assertLessEqual(rep.avg1_dh, rep.df)
        self.assertLessEqual(rep.df, rep.avg0_dh)
        # Exact reorganization free energy = beta^-1 KL(p || p0) >= 0
        self.assertAlmostEqual(rep.reorg_free_energy, rep.kl_1_0 / beta, places=13)
        self.assertGreater(rep.reorg_free_energy, 0.0)
        # Exact Jeffreys work-dissipation identity
        self.assertAlmostEqual(rep.avg0_dh - rep.avg1_dh, rep.jeffreys_dissipation, places=13)

        # Constant perturbation yields zero KL, zero reorganization cost, zero dissipation
        const_rep = gibbs_bogoliubov_eval(h0, [2.0, 2.0, 2.0, 2.0], beta)
        self.assertAlmostEqual(const_rep.df, 2.0, places=13)
        self.assertAlmostEqual(const_rep.reorg_free_energy, 0.0, places=13)
        self.assertAlmostEqual(const_rep.jeffreys_dissipation, 0.0, places=13)

    def test_isoequilibrium_detuning(self) -> None:
        dg0 = Fraction(-10)
        t_c = Fraction(300)
        ds = Fraction(-1, 20)
        # Exact cancellation at T = T_c
        dg_eq, gap_eq = isoequilibrium_detuning_exact(dg0, t_c, ds, t_c)
        self.assertEqual(dg_eq, dg0)
        self.assertEqual(gap_eq, Fraction(0))
        # Detuned temperature scales strictly by |1 - T / T_c|
        temp = Fraction(330)
        _, gap = isoequilibrium_detuning_exact(dg0, t_c, ds, temp)
        self.assertEqual(gap, abs(1 - temp / t_c) * abs(t_c * ds))

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            vant_hoff_eec_exact([Fraction(300)])
        with self.assertRaises(ValueError):
            vant_hoff_eec_exact([Fraction(300), Fraction(300)])
        with self.assertRaises(ValueError):
            heat_capacity_window_eval(1.0, 0.0, 300.0, 310.0)
        with self.assertRaises(ValueError):
            gibbs_bogoliubov_eval([0.0], [1.0], 0.0)


class OlsDerivationTests(unittest.TestCase):
    """The van 't Hoff statistics are derived from the actual least-squares problem."""

    def test_ols_is_unique_minimizer_by_brute_force(self) -> None:
        rng = random.Random(1)
        for _ in range(20):
            n = rng.randint(2, 6)
            xs = [Fraction(rng.randint(1, 30), 7) for _ in range(n)]
            if len(set(xs)) < 2:
                continue
            ys = [Fraction(rng.randint(-20, 20), 3) for _ in range(n)]
            a, b = ols_fit_exact(xs, ys)

            def ssr(p: Fraction, q: Fraction) -> Fraction:
                return sum((y - p - q * x) ** 2 for x, y in zip(xs, ys, strict=True))

            best = ssr(a, b)
            for da in (Fraction(-1, 3), Fraction(0), Fraction(1, 5)):
                for db in (Fraction(-1, 4), Fraction(0), Fraction(1, 9)):
                    if (da, db) != (0, 0):
                        self.assertGreater(ssr(a + da, b + db), best)

    def test_enumerated_covariances_match_closed_forms(self) -> None:
        temps = [Fraction(t) for t in (280, 290, 300, 310, 320, 330)]
        gas, sigma = Fraction(2), Fraction(3, 10)
        var_h, cov_hs, var_s = estimator_covariances_enumerated(temps, gas, sigma)
        res = vant_hoff_eec_exact(temps)
        n = len(temps)
        s_xx = res.s_x2 * n
        self.assertEqual(var_h, gas**2 * sigma**2 / s_xx)
        self.assertEqual(cov_hs, gas**2 * sigma**2 * res.x_bar / s_xx)
        self.assertEqual(var_s, gas**2 * sigma**2 * (Fraction(1, n) + res.x_bar**2 / s_xx))
        # harmonic-mean slope and squared correlation, computed from the enumerated values
        self.assertEqual(var_h / cov_hs, res.t_harmonic)
        self.assertEqual(cov_hs**2 / (var_h * var_s), res.rho_sq)
        self.assertGreaterEqual(cov_hs**2 / (var_h * var_s), res.spurious_rho_sq_floor)

    def test_two_point_and_unequal_windows(self) -> None:
        # n = 2: Popoviciu bound attained; enumeration still agrees
        temps = [Fraction(300), Fraction(450)]
        var_h, cov_hs, var_s = estimator_covariances_enumerated(temps, Fraction(1), Fraction(1))
        res = vant_hoff_eec_exact(temps)
        self.assertEqual(res.s_x2, res.popoviciu_sx2_upper)
        self.assertEqual(var_h / cov_hs, res.t_harmonic)
        self.assertEqual(cov_hs**2 / (var_h * var_s), res.rho_sq)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            ols_fit_exact([Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)])
        with self.assertRaises(ValueError):
            estimator_covariances_enumerated([Fraction(300)], Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            estimator_covariances_enumerated(
                [Fraction(300), Fraction(310)], Fraction(0), Fraction(1)
            )
        with self.assertRaises(ValueError):
            estimator_covariances_enumerated(
                [Fraction(300), Fraction(300)], Fraction(1), Fraction(1)
            )


if __name__ == "__main__":
    unittest.main()
