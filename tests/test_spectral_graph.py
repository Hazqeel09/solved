"""Tests for spectral graph Laplacian, Easy/Hard Cheeger bounds, and edge monotonicity."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.spectral_graph import (
    cut_conductance_rayleigh,
    laplacian_energy,
    min_sweep_conductance,
    normalized_rayleigh_quotient,
)


class SpectralGraphTests(unittest.TestCase):
    def test_laplacian_energy_identity_and_bipartite_ceiling(self) -> None:
        # 4-cycle (bipartite): alternating (+1, -1, +1, -1) attains normalized Rayleigh = 2
        c4 = [
            [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        ]
        x_const = [Fraction(3), Fraction(3), Fraction(3), Fraction(3)]
        q0, e0 = laplacian_energy(c4, x_const)
        self.assertEqual(q0, Fraction(0))
        self.assertEqual(e0, Fraction(0))

        x_bip = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)]
        qb, eb = laplacian_energy(c4, x_bip)
        self.assertEqual(qb, eb)
        self.assertEqual(normalized_rayleigh_quotient(c4, x_bip), Fraction(2))

        # Non-bipartite triangle K3 stays strictly below 2
        k3 = [
            [Fraction(0), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(1), Fraction(1), Fraction(0)],
        ]
        self.assertLess(
            normalized_rayleigh_quotient(k3, [Fraction(1), Fraction(-1), Fraction(0)]), 2
        )

    def test_easy_and_hard_cheeger_bounds(self) -> None:
        # Path graph P4 with unit weights
        p4 = [
            [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        ]
        res = cut_conductance_rayleigh(p4, {0, 1})
        self.assertEqual(res["orth"], Fraction(0))
        self.assertEqual(res["rayleigh"], res["exact_formula"])
        self.assertLessEqual(res["rayleigh"], res["easy_cheeger_bound"])

        # Hard Cheeger sweep bound phi^2 / 2 <= R(f) on sorted nonnegative f ending at 0
        f = [Fraction(5), Fraction(3), Fraction(1), Fraction(0)]
        phi_min, rq = min_sweep_conductance(p4, f)
        self.assertLessEqual(phi_min * phi_min / 2, rq)

    def test_rayleigh_edge_monotonicity(self) -> None:
        w = [
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(0), Fraction(1), Fraction(0)],
        ]
        w_plus = [
            [Fraction(0), Fraction(1), Fraction(2)],
            [Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(2), Fraction(1), Fraction(0)],
        ]
        x = [Fraction(2), Fraction(-1), Fraction(5)]
        self.assertLessEqual(laplacian_energy(w, x)[1], laplacian_energy(w_plus, x)[1])

    def test_input_validation(self) -> None:
        with self.assertRaises(ValueError):
            laplacian_energy(
                [[Fraction(0), Fraction(1)], [Fraction(2), Fraction(0)]], [Fraction(1), Fraction(0)]
            )
        with self.assertRaises(ValueError):
            cut_conductance_rayleigh(
                [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]], set()
            )
        with self.assertRaises(ValueError):
            min_sweep_conductance(
                [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]], [Fraction(1), Fraction(1)]
            )


if __name__ == "__main__":
    unittest.main()
