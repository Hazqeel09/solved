"""Tests for Benamou-Brenier action, OT crossing penalty, and CFM objective equivalence."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.flow_matching import (
    benamou_brenier_discrete_action,
    cfm_loss_decomposition,
    ot_crossing_penalty_1d,
)


class FlowMatchingTests(unittest.TestCase):
    def test_benamou_brenier_straightness_and_ot_crossing(self) -> None:
        # Non-straight 2-step path vs straight path
        a, d2, ex = benamou_brenier_discrete_action(
            [[Fraction(1), Fraction(3)], [Fraction(3), Fraction(1)]]
        )
        self.assertEqual(a, d2 + ex)
        self.assertEqual(d2, Fraction(32))
        self.assertGreater(ex, 0)

        a_s, d2_s, ex_s = benamou_brenier_discrete_action(
            [[Fraction(2), Fraction(2)], [Fraction(2), Fraction(2)]]
        )
        self.assertEqual(ex_s, Fraction(0))
        self.assertEqual(a_s, d2_s)

        pen = ot_crossing_penalty_1d(Fraction(1), Fraction(4), Fraction(2), Fraction(7))
        self.assertEqual(pen, Fraction(30))

    def test_cfm_equivalence_and_validation(self) -> None:
        w = [Fraction(1, 3), Fraction(2, 3)]
        v = [Fraction(1), Fraction(4)]
        cfm, fm, off = cfm_loss_decomposition(w, v, Fraction(5))
        self.assertEqual(cfm, fm + off)
        cfm_opt, fm_opt, off_opt = cfm_loss_decomposition(w, v, Fraction(3))  # vbar = 3
        self.assertEqual(fm_opt, Fraction(0))
        self.assertEqual(cfm_opt, off_opt)
        self.assertEqual(off, off_opt)

        with self.assertRaises(ValueError):
            benamou_brenier_discrete_action([])
        with self.assertRaises(ValueError):
            ot_crossing_penalty_1d(Fraction(2), Fraction(2), Fraction(1), Fraction(3))
        with self.assertRaises(ValueError):
            cfm_loss_decomposition([Fraction(1, 2)], [Fraction(1)], Fraction(0))


if __name__ == "__main__":
    unittest.main()
