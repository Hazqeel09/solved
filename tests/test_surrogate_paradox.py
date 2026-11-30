"""Exact unit tests for surrogate-paradox geometry and partial identification (Entry 28)."""

from __future__ import annotations

import math
import unittest
from fractions import Fraction

from solved.surrogate_paradox import (
    manski_ate_exact,
    simpson_analysis_exact,
    surrogate_cone_eval,
)


class SurrogateParadoxTests(unittest.TestCase):
    def test_surrogate_paradox_threshold_and_4pt_witness(self) -> None:
        # Below threshold: rho_TS = 0.7, rho_SY = 0.7 => 0.49 + 0.49 = 0.98 < 1 -> paradox possible!
        low = surrogate_cone_eval(0.7, 0.7)
        self.assertFalse(low.paradox_impossible)
        self.assertLess(low.lower_bound, 0.0)
        # Explicit 4-point uniform witness achieves exact lower bound < 0
        a = math.sqrt(1.0 - 0.7**2)
        b = math.sqrt(1.0 - 0.7**2)
        s_vec = [1.0, 1.0, -1.0, -1.0]
        z_vec = [1.0, -1.0, 1.0, -1.0]
        t_vec = [0.7 * s + a * z for s, z in zip(s_vec, z_vec, strict=True)]
        y_vec = [0.7 * s - b * z for s, z in zip(s_vec, z_vec, strict=True)]
        cov_ty = sum(t * y for t, y in zip(t_vec, y_vec, strict=True)) / 4.0
        self.assertAlmostEqual(cov_ty, low.lower_bound, places=14)
        self.assertLess(cov_ty, 0.0)

        # Boundary: 0.6^2 + 0.8^2 = 1.0 => lower bound is identically 0
        bnd = surrogate_cone_eval(0.6, 0.8)
        self.assertFalse(bnd.paradox_impossible)
        self.assertAlmostEqual(bnd.lower_bound, 0.0, places=15)

        # Above threshold: 0.8^2 + 0.8^2 = 1.28 > 1 -> paradox strictly impossible!
        hi = surrogate_cone_eval(0.8, 0.8)
        self.assertTrue(hi.paradox_impossible)
        self.assertGreater(hi.lower_bound, 0.0)

    def test_simpson_reversal_cone_and_imbalance_floor(self) -> None:
        b1, b2 = Fraction(10), Fraction(0)
        d1, d2 = Fraction(2), Fraction(3)
        # Balanced assignment p = q = 1/3 cannot reverse
        bal = simpson_analysis_exact(b1, b2, d1, d2, Fraction(1, 3), Fraction(1, 3))
        self.assertFalse(bal.reversed_sign)
        self.assertGreaterEqual(bal.delta_agg, bal.min_stratum_effect)

        # Reversal at p = 1/10, q = 9/10 => imbalance 4/5 > min(2,3)/10 = 1/5
        rev = simpson_analysis_exact(b1, b2, d1, d2, Fraction(1, 10), Fraction(9, 10))
        self.assertTrue(rev.reversed_sign)
        self.assertIsNotNone(rev.min_imbalance_floor)
        assert rev.min_imbalance_floor is not None
        self.assertGreater(rev.imbalance, rev.min_imbalance_floor)

        # Zero baseline difference never reverses
        flat = simpson_analysis_exact(Fraction(5), Fraction(5), d1, d2, Fraction(0), Fraction(1))
        self.assertFalse(flat.reversed_sign)
        self.assertIsNone(flat.min_imbalance_floor)

    def test_manski_partial_id_and_missingness_wall(self) -> None:
        a, b = Fraction(0), Fraction(1)
        # Small missingness: q1 = 1/10, q0 = 1/10, mu1 = 9/10, mu0 = 1/10 => identified positive
        ident = manski_ate_exact(
            a, b, Fraction(1, 10), Fraction(1, 10), Fraction(9, 10), Fraction(1, 10)
        )
        self.assertEqual(ident.width, Fraction(1, 5))
        self.assertTrue(ident.sign_identified_positive)
        self.assertFalse(ident.missingness_wall_hit)
        self.assertEqual(ident.ate_lower, Fraction(31, 50))

        # Combined missingness q1 + q0 = 1 hits impossibility wall even with extreme mu1 = 1, mu0 = 0
        wall = manski_ate_exact(a, b, Fraction(1, 2), Fraction(1, 2), Fraction(1), Fraction(0))
        self.assertTrue(wall.missingness_wall_hit)
        self.assertFalse(wall.sign_identified_positive)
        self.assertEqual(wall.ate_lower, Fraction(0))

        # q1 + q0 > 1 forces strictly negative lower bound even for best-possible data
        beyond = manski_ate_exact(a, b, Fraction(3, 5), Fraction(3, 5), Fraction(1), Fraction(0))
        self.assertLess(beyond.ate_lower, 0)
        self.assertFalse(beyond.sign_identified_positive)

    def test_invalid_inputs_rejected(self) -> None:
        with self.assertRaises(ValueError):
            surrogate_cone_eval(1.1, 0.5)
        with self.assertRaises(ValueError):
            simpson_analysis_exact(
                Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(0)
            )
        with self.assertRaises(ValueError):
            manski_ate_exact(
                Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(1)
            )


if __name__ == "__main__":
    unittest.main()
