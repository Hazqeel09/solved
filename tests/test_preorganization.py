"""Exact and numerical unit tests for solved.preorganization."""

from __future__ import annotations

import math
import random
import unittest
from fractions import Fraction

import mpmath

from solved.preorganization import (
    boltzmann_dist,
    char_poly_value,
    cs_generator,
    cs_slow_rate,
    reorganization_audit,
    rigidification_shift,
    series_pathway_crossover_exact,
    series_pathway_ratio_exact,
)


class PreorganizationTests(unittest.TestCase):
    def test_reorganization_strain_entropy_and_variance_ceiling(self) -> None:
        e0 = [0.0, 0.5, 1.2, 2.0]
        v_int = [-1.0, -3.5, -0.5, -4.0]
        beta = 1.6
        aud = reorganization_audit(e0, v_int, beta=beta)
        self.assertAlmostEqual(
            aud.delta_f_bind, aud.mean_interaction_bound + aud.delta_f_reorg, places=12
        )
        self.assertAlmostEqual(
            aud.delta_f_reorg, aud.strain_enthalpy + aud.entropy_penalty, places=12
        )
        self.assertGreaterEqual(aud.delta_f_reorg, 0.0)

        # Popoviciu variance ceiling: Delta F_reorg <= (1/8) beta (max(V) - min(V))^2
        v_span = max(v_int) - min(v_int)
        self.assertLessEqual(aud.delta_f_reorg, 0.125 * beta * v_span * v_span + 1e-12)

        # Constant interaction V gives exact zero reorganization penalty
        aud_c = reorganization_audit(e0, [-2.0] * 4, beta=beta)
        self.assertAlmostEqual(aud_c.delta_f_reorg, 0.0, places=12)

    def test_rigidification_gain_and_overrigidification_penalty(self) -> None:
        e0 = [0.0, 0.2, 1.5, 2.2]
        v_int = [0.0, -0.2, -5.0, -4.5]
        beta = 1.2
        # Good macrocyclization capturing the competent high-affinity conformations {2, 3}
        ddf_good, p_good, q_good = rigidification_shift(e0, v_int, [2, 3], beta=beta)
        self.assertLess(p_good, q_good)
        self.assertLess(ddf_good, 0.0)
        self.assertAlmostEqual(ddf_good, math.log(p_good / q_good) / beta, places=12)

        # Over-rigidification into non-competent states {0, 1} strictly HURTS binding!
        ddf_bad, p_bad, q_bad = rigidification_shift(e0, v_int, [0, 1], beta=beta)
        self.assertGreater(p_bad, q_bad)
        self.assertGreater(ddf_bad, 0.0)
        self.assertAlmostEqual(ddf_bad, math.log(p_bad / q_bad) / beta, places=12)

    def test_cs_relaxation_tricotomy_all_three_regimes(self) -> None:
        cs = [0.0, 0.1, 0.5, 2.0, 10.0, 100.0]

        # Regime 1: koff == k1 -> identically constant k_obs(c) == k1
        for c in cs:
            self.assertAlmostEqual(cs_slow_rate(3.0, 5.0, 2.0, 3.0, c), 3.0, places=12)

        # Regime 2: koff < k1 -> kinetic reversal (strictly increasing, in [koff, k1))
        rates_inc = [cs_slow_rate(4.0, 3.0, 2.0, 1.0, c) for c in cs]
        self.assertAlmostEqual(rates_inc[0], 1.0, places=12)
        for a, b in zip(rates_inc[:-1], rates_inc[1:], strict=True):
            self.assertLess(a, b)
            self.assertLess(b, 4.0)

        # Regime 3: k1 < koff -> classical strict decrease, strictly above k1
        rates_dec = [cs_slow_rate(1.5, 2.5, 2.0, 4.0, c) for c in cs]
        for a, b in zip(rates_dec[:-1], rates_dec[1:], strict=True):
            self.assertGreater(a, b)
            self.assertGreater(b, 1.5)

        # Edge case: koff == k1 + km1 at c = 0 (zero discriminant boundary!)
        self.assertAlmostEqual(cs_slow_rate(1.5, 2.5, 2.0, 4.0, 0.0), 4.0, places=12)

    def test_cs_if_flux_crossover_exact(self) -> None:
        k1, k2s, kon1, kon2 = Fraction(2), Fraction(10), Fraction(1), Fraction(5)
        c_star = series_pathway_crossover_exact(k1, k2s, kon1, kon2)
        self.assertEqual(c_star, Fraction(2))
        self.assertEqual(series_pathway_ratio_exact(k1, k2s, kon1, kon2, c_star), Fraction(1))
        self.assertGreater(
            series_pathway_ratio_exact(k1, k2s, kon1, kon2, Fraction(1)), Fraction(1)
        )
        self.assertLess(series_pathway_ratio_exact(k1, k2s, kon1, kon2, Fraction(4)), Fraction(1))

    def test_slow_rate_is_root_of_explicit_rate_matrix_charpoly(self) -> None:
        """Oracle: det(lam I + Q) of the explicit 3x3 matrix vanishes at the closed form."""
        rng = random.Random(3)
        for _ in range(60):
            k1, km1, kon, koff = (Fraction(rng.randint(1, 20), rng.randint(1, 6)) for _ in range(4))
            c = Fraction(rng.randint(0, 40), rng.randint(1, 8))
            q = cs_generator(k1, km1, kon, koff, c)
            lam = cs_slow_rate(float(k1), float(km1), float(kon), float(koff), float(c))
            # scale-aware tolerance: float sanity check, not a certificate
            self.assertLess(abs(float(char_poly_value(q, Fraction(lam)))), 1e-7 * (1 + lam) ** 3)
            # columns of Q sum to zero (probability conservation) -> lam = 0 is an eigenvalue
            self.assertEqual(char_poly_value(q, 0), 0)
            self.assertEqual([sum(row[j] for row in q) for j in range(3)], [0, 0, 0])

    @mpmath.workdps(50)
    def test_tricotomy_on_rational_parameter_grid_high_precision(self) -> None:
        """Brute force over a grid with 50-digit arithmetic (sign of every adjacent difference)."""

        def rate(k1, km1, kon, koff, c):
            sig = k1 + km1 + kon * c + koff
            delta = k1 * kon * c + (k1 + km1) * koff
            return (sig - mpmath.sqrt(sig * sig - 4 * delta)) / 2

        vals = [Fraction(1, 2), Fraction(1), Fraction(3), Fraction(7)]
        cs = [mpmath.mpf(x) for x in (0, "0.25", 1, 4, 16, 64)]
        for k1 in vals:
            for koff in vals:
                for km1 in (Fraction(1, 3), Fraction(5)):
                    for kon in (Fraction(1, 5), Fraction(2)):
                        seq = [
                            rate(
                                mpmath.mpf(k1.numerator) / k1.denominator,
                                mpmath.mpf(km1.numerator) / km1.denominator,
                                mpmath.mpf(kon.numerator) / kon.denominator,
                                mpmath.mpf(koff.numerator) / koff.denominator,
                                c,
                            )
                            for c in cs
                        ]
                        diffs = [b - a for a, b in zip(seq[:-1], seq[1:], strict=True)]
                        if koff < k1:
                            self.assertTrue(all(d > 0 for d in diffs))
                        elif koff > k1:
                            self.assertTrue(all(d < 0 for d in diffs))
                        else:
                            self.assertTrue(all(abs(d) < mpmath.mpf(10) ** -40 for d in diffs))

    @mpmath.workdps(40)
    def test_rigidification_shift_matches_high_precision_partition_sums(self) -> None:
        e0 = [mpmath.mpf(x) for x in ("0", "0.3", "1.1", "2.4", "0.9")]
        v = [mpmath.mpf(x) for x in ("-0.5", "-2", "-3.5", "-1", "-4")]
        beta = mpmath.mpf("1.3")

        def lnz(energies):
            return mpmath.log(sum(mpmath.exp(-beta * e) for e in energies))

        for subset in ([0], [2, 4], [1, 2, 3], [0, 1, 2, 3, 4]):
            df_full = -(lnz([a + b for a, b in zip(e0, v)]) - lnz(e0)) / beta
            df_sub = -(lnz([e0[i] + v[i] for i in subset]) - lnz([e0[i] for i in subset])) / beta
            p_a = sum(mpmath.exp(-beta * e0[i]) for i in subset) / mpmath.exp(lnz(e0))
            q_a = sum(mpmath.exp(-beta * (e0[i] + v[i])) for i in subset) / mpmath.exp(
                lnz([a + b for a, b in zip(e0, v)])
            )
            self.assertLess(
                abs((df_sub - df_full) - mpmath.log(p_a / q_a) / beta), mpmath.mpf(10) ** -30
            )
        # full space: shift is exactly zero
        _, p_all, q_all = rigidification_shift([0.0, 1.0], [-1.0, -2.0], [0, 1])
        self.assertAlmostEqual(p_all, 1.0, places=12)
        self.assertAlmostEqual(q_all, 1.0, places=12)

    def test_series_ratio_against_direct_pathway_rates(self) -> None:
        rng = random.Random(5)
        for _ in range(60):
            k1, k2s, kon1, kon2, c = (
                Fraction(rng.randint(1, 30), rng.randint(1, 7)) for _ in range(5)
            )
            j_cs = k1 * kon2 * c / (k1 + kon2 * c)
            j_if = kon1 * c * k2s / (k2s + kon1 * c)
            self.assertEqual(series_pathway_ratio_exact(k1, k2s, kon1, kon2, c), j_cs / j_if)
            if (kon2 - kon1) * (k2s - k1) > 0:
                cstar = series_pathway_crossover_exact(k1, k2s, kon1, kon2)
                self.assertEqual(series_pathway_ratio_exact(k1, k2s, kon1, kon2, cstar), 1)
                sgn = 1 if kon2 > kon1 else -1
                self.assertGreater(
                    sgn * (series_pathway_ratio_exact(k1, k2s, kon1, kon2, cstar / 2) - 1), 0
                )
                self.assertLess(
                    sgn * (series_pathway_ratio_exact(k1, k2s, kon1, kon2, cstar * 2) - 1), 0
                )

    def test_variance_ceiling_numerical_sanity(self) -> None:
        """Non-certificate check of KL/beta <= beta sigma^2/2 with sigma^2 = max_lambda Var."""
        e0 = [0.0, 0.4, 1.0, 2.5]
        v = [-2.0, -0.5, -4.0, 0.0]
        for beta in (0.3, 1.0, 2.5):
            aud = reorganization_audit(e0, v, beta=beta)
            sig2 = 0.0
            for i in range(0, 101):
                lam = i / 100
                p = boltzmann_dist([a + lam * b for a, b in zip(e0, v)], beta)
                m = sum(x * y for x, y in zip(p, v))
                sig2 = max(sig2, sum(x * (y - m) ** 2 for x, y in zip(p, v)))
            self.assertLessEqual(aud.delta_f_reorg, 0.5 * beta * sig2 + 1e-12)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            cs_generator(1, 1, 1, 0, 1)
        with self.assertRaises(ValueError):
            boltzmann_dist([], 1.0)
        with self.assertRaises(ValueError):
            cs_slow_rate(1.0, 1.0, 1.0, 1.0, -0.1)
        with self.assertRaises(ValueError):
            series_pathway_crossover_exact(5, 2, 1, 5)


if __name__ == "__main__":
    unittest.main()
