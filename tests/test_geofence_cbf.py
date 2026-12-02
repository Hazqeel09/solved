"""Tests for dynamic geofence standoff radius, discrete-time CBF invariance, and QP filter."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.geofence_cbf import (
    cbf_qp_safety_filter,
    discrete_cbf_lower_bound,
    intersample_safety_margin,
    minimum_standoff_radius,
)


class GeofenceCBFTests(unittest.TestCase):
    def test_minimum_standoff_radius_and_degradation(self) -> None:
        r_nom = minimum_standoff_radius(
            v_agent=Fraction(3),
            v_obstacle=Fraction(3, 2),
            a_brake=Fraction(15),
            degradation=Fraction(1),
            delay=Fraction(1, 20),
            loc_error=Fraction(1, 10),
        )
        r_deg = minimum_standoff_radius(
            v_agent=Fraction(3),
            v_obstacle=Fraction(3, 2),
            a_brake=Fraction(15),
            degradation=Fraction(7, 10),
            delay=Fraction(1, 20),
            loc_error=Fraction(1, 10),
        )
        self.assertGreater(r_deg, r_nom)
        # Verify exact decomposition: braking + reaction + obstacle advance + loc_error
        self.assertEqual(
            r_nom,
            Fraction(9, 30)
            + Fraction(3, 20)
            + Fraction(3, 2) * (Fraction(1, 20) + Fraction(1, 5))
            + Fraction(1, 10),
        )

    def test_discrete_cbf_and_intersample_margin(self) -> None:
        h0 = Fraction(5)
        for k in range(6):
            self.assertGreaterEqual(discrete_cbf_lower_bound(h0, Fraction(1, 4), k), 0)
        self.assertEqual(discrete_cbf_lower_bound(h0, Fraction(1), 1), Fraction(0))
        self.assertEqual(intersample_safety_margin(Fraction(6), Fraction(1, 50)), Fraction(3, 50))

    def test_cbf_qp_filter_feasibility_and_pythagorean_optimality(self) -> None:
        a = [Fraction(3), Fraction(4)]
        b = Fraction(-10)
        u_nom = [Fraction(0), Fraction(0)]  # g = -10 < 0 -> projects to (6/5, 8/5)
        u_star = cbf_qp_safety_filter(a, b, u_nom)
        self.assertEqual(u_star, [Fraction(6, 5), Fraction(8, 5)])
        self.assertEqual(sum(ai * ui for ai, ui in zip(a, u_star, strict=True)) + b, 0)

        # Any feasible u obeys ||u - u_nom||^2 >= ||u_star - u_nom||^2 + ||u - u_star||^2
        for u in ([Fraction(4), Fraction(0)], [Fraction(2), Fraction(2)], u_star):
            self.assertGreaterEqual(sum(ai * ui for ai, ui in zip(a, u, strict=True)) + b, 0)
            lhs = sum((ui - ni) ** 2 for ui, ni in zip(u, u_nom, strict=True))
            rhs = sum((si - ni) ** 2 for si, ni in zip(u_star, u_nom, strict=True)) + sum(
                (ui - si) ** 2 for ui, si in zip(u, u_star, strict=True)
            )
            self.assertGreaterEqual(lhs, rhs)

        # Already feasible nominal control passes through untouched
        u_safe = [Fraction(4), Fraction(1)]
        self.assertEqual(cbf_qp_safety_filter(a, b, u_safe), u_safe)

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            minimum_standoff_radius(
                Fraction(1), Fraction(1), Fraction(10), Fraction(0), Fraction(0), Fraction(0)
            )
        with self.assertRaises(ValueError):
            discrete_cbf_lower_bound(Fraction(1), Fraction(3, 2), 1)
        with self.assertRaises(ValueError):
            cbf_qp_safety_filter(
                [Fraction(0), Fraction(0)], Fraction(0), [Fraction(1), Fraction(1)]
            )


if __name__ == "__main__":
    unittest.main()
