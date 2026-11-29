"""Exact and numerical unit tests for solved.preorganization."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.preorganization import (
    boltzmann_dist,
    cs_if_crossover_exact,
    cs_if_flux_ratio_exact,
    cs_slow_rate,
    reorganization_audit,
    rigidification_shift,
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
        c_star = cs_if_crossover_exact(k1, k2s, kon1, kon2)
        self.assertEqual(c_star, Fraction(2))
        self.assertEqual(cs_if_flux_ratio_exact(k1, k2s, kon1, kon2, c_star), Fraction(1))
        self.assertGreater(cs_if_flux_ratio_exact(k1, k2s, kon1, kon2, Fraction(1)), Fraction(1))
        self.assertLess(cs_if_flux_ratio_exact(k1, k2s, kon1, kon2, Fraction(4)), Fraction(1))

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            boltzmann_dist([], 1.0)
        with self.assertRaises(ValueError):
            cs_slow_rate(1.0, 1.0, 1.0, 1.0, -0.1)
        with self.assertRaises(ValueError):
            cs_if_crossover_exact(5, 2, 1, 5)


if __name__ == "__main__":
    unittest.main()
