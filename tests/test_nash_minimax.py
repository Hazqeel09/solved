"""Unit tests for solved.nash_minimax."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.nash_minimax import (
    nash_exploitability,
    rps_payoff,
    two_by_two_saddle,
)


class NashMinimaxTests(unittest.TestCase):
    def test_rps_saddle_and_exploitability(self) -> None:
        unif = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
        for opp in (
            (Fraction(1), Fraction(0), Fraction(0)),
            (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
            (Fraction(0), Fraction(0), Fraction(1)),
        ):
            self.assertEqual(rps_payoff(unif, opp), Fraction(0))
        self.assertEqual(
            rps_payoff(
                (Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(1), Fraction(0))
            ),
            Fraction(-1),
        )

        a, b, c, d = Fraction(3), Fraction(1), Fraction(2), Fraction(4)
        p_s, q_s, v_s = two_by_two_saddle(a, b, c, d)
        self.assertEqual(v_s, Fraction(10, 10))
        for opp_q in (Fraction(0), Fraction(1, 3), Fraction(1)):
            u_val = p_s * (a * opp_q - b * (1 - opp_q)) + (1 - p_s) * (-c * opp_q + d * (1 - opp_q))
            self.assertEqual(u_val, v_s)

        self.assertEqual(
            nash_exploitability(Fraction(2), Fraction(3), Fraction(2), Fraction(3)), Fraction(0)
        )
        self.assertEqual(
            nash_exploitability(Fraction(1), Fraction(2), Fraction(4), Fraction(3)), Fraction(4)
        )

    def test_validation(self) -> None:
        with self.assertRaises(ValueError):
            two_by_two_saddle(Fraction(0), Fraction(1), Fraction(1), Fraction(1))
        with self.assertRaises(ValueError):
            nash_exploitability(Fraction(3), Fraction(1), Fraction(2), Fraction(1))


if __name__ == "__main__":
    unittest.main()
