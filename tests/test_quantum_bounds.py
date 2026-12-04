"""Unit tests for solved.quantum_bounds."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.quantum_bounds import (
    depolarizing_output_fidelity,
    fuchs_van_de_graaf_bounds,
    schrodinger_robertson_check,
)


class QuantumBoundsTests(unittest.TestCase):
    def test_sr_fuchs_and_depolarizing(self) -> None:
        lhs, rhs = schrodinger_robertson_check(
            [Fraction(1), Fraction(2)],
            [Fraction(-1), Fraction(3)],
            [Fraction(2), Fraction(1)],
            [Fraction(4), Fraction(-2)],
        )
        self.assertLessEqual(lhs, rhs)

        lo, tv, hi = fuchs_van_de_graaf_bounds([0.7, 0.2, 0.1], [0.25, 0.5, 0.25])
        self.assertLessEqual(lo, tv + 1e-15)
        self.assertLessEqual(tv, hi + 1e-15)

        f_out = depolarizing_output_fidelity(Fraction(1, 5), 4, Fraction(9, 10))
        self.assertGreater(f_out, Fraction(1, 4))
        self.assertLess(f_out, Fraction(9, 10))

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            schrodinger_robertson_check([], [], [], [])
        with self.assertRaises(ValueError):
            fuchs_van_de_graaf_bounds([0.5, 0.6], [0.5, 0.5])
        with self.assertRaises(ValueError):
            depolarizing_output_fidelity(Fraction(0), 2, Fraction(3, 4))


if __name__ == "__main__":
    unittest.main()
