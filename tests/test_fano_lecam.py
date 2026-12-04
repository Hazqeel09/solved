"""Unit tests for solved.fano_lecam."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.fano_lecam import (
    fano_error_floor,
    kl_sample_complexity_wall,
    lecam_pinsker_floor,
    lecam_tv_lower_bound,
)


class FanoLeCamTests(unittest.TestCase):
    def test_lecam_pinsker_fano_and_kl_wall(self) -> None:
        p = [Fraction(3, 5), Fraction(2, 5)]
        q = [Fraction(2, 5), Fraction(3, 5)]
        tv, floor = lecam_tv_lower_bound(p, q, Fraction(10))
        self.assertEqual(tv, Fraction(1, 5))
        self.assertEqual(floor, Fraction(4))

        # Pinsker KL = 0.5 => sqrt(0.25) = 0.5 => floor = (10/2)*(1 - 0.5) = 2.5
        self.assertAlmostEqual(lecam_pinsker_floor(10.0, 0.5), 2.5, places=14)
        self.assertGreater(lecam_pinsker_floor(1.0, 1.5), 0.0)

        pe_lb = fano_error_floor(16, 0.5)
        self.assertGreater(pe_lb, 0.5)

        n1 = kl_sample_complexity_wall(Fraction(1), Fraction(2), Fraction(1, 5))
        n2 = kl_sample_complexity_wall(Fraction(1), Fraction(2), Fraction(1, 10))
        self.assertEqual(n2, Fraction(4) * n1)

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            lecam_tv_lower_bound([Fraction(1, 2)], [Fraction(1)], Fraction(1))
        with self.assertRaises(ValueError):
            lecam_pinsker_floor(0.0, 0.1)
        with self.assertRaises(ValueError):
            fano_error_floor(1, 0.0)
        with self.assertRaises(ValueError):
            kl_sample_complexity_wall(Fraction(1), Fraction(1), Fraction(0))


if __name__ == "__main__":
    unittest.main()
