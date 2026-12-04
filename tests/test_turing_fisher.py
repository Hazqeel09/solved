"""Unit tests for solved.turing_fisher."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.turing_fisher import (
    fisher_kpp_min_speed,
    turing_critical_wavenumber_sq,
    turing_det_poly,
    turing_onset_margin,
)


class TuringFisherTests(unittest.TestCase):
    def test_equal_diff_turing_onset_and_fisher(self) -> None:
        # Homogeneously stable activator-inhibitor: a=1, b=-2, c=2, d=-3 => tr=-2, det=1
        a, b, c, d = Fraction(1), Fraction(-2), Fraction(2), Fraction(-3)
        for q in (Fraction(0), Fraction(1, 2), Fraction(3), Fraction(10)):
            self.assertGreater(turing_det_poly(Fraction(2), Fraction(2), a, b, c, d, q), 0)

        # Differential diffusion Du=1, Dv=20 triggers Turing instability: Dv*a + Du*d = 17 > 2*sqrt(20)
        du, dv = Fraction(1), Fraction(20)
        qc = turing_critical_wavenumber_sq(du, dv, a, d)
        self.assertEqual(qc, Fraction(17, 40))
        h_min = turing_det_poly(du, dv, a, b, c, d, qc)
        self.assertLess(h_min, 0)
        for q in (Fraction(0), Fraction(1, 4), Fraction(1)):
            self.assertEqual(
                turing_det_poly(du, dv, a, b, c, d, q),
                h_min + du * dv * (q - qc) * (q - qc),
            )
        self.assertGreater(turing_onset_margin(1.0, 20.0, 1.0, -2.0, 2.0, -3.0), 0.0)
        self.assertLess(turing_onset_margin(1.0, 5.0, 1.0, -2.0, 2.0, -3.0), 0.0)

        c_star, lam_star = fisher_kpp_min_speed(2.0, 8.0)
        self.assertAlmostEqual(c_star, 8.0, places=14)
        self.assertAlmostEqual(lam_star, -2.0, places=14)
        self.assertAlmostEqual(2.0 * lam_star**2 + c_star * lam_star + 8.0, 0.0, places=14)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            turing_det_poly(
                Fraction(-1),
                Fraction(1),
                Fraction(1),
                Fraction(0),
                Fraction(0),
                Fraction(-2),
                Fraction(1),
            )
        with self.assertRaises(ValueError):
            turing_critical_wavenumber_sq(Fraction(0), Fraction(1), Fraction(1), Fraction(-2))
        with self.assertRaises(ValueError):
            turing_onset_margin(1.0, 2.0, 1.0, 2.0, 2.0, 1.0)
        with self.assertRaises(ValueError):
            fisher_kpp_min_speed(0.0, 1.0)


if __name__ == "__main__":
    unittest.main()
