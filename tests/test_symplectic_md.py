"""Tests for Velocity-Verlet shadow Hamiltonian conservation vs. Euler blow-up and Langevin FDT."""

from __future__ import annotations

import unittest
from fractions import Fraction

from solved.symplectic_md import (
    euler_step,
    langevin_fdt_noise_var,
    mech_energy,
    verlet_shadow_hamiltonian,
    verlet_step,
)


class SymplecticMDTests(unittest.TestCase):
    def test_euler_blowup_and_exact_verlet_shadow_conservation(self) -> None:
        omega, h = Fraction(2), Fraction(1, 2)  # omega * h = 1 < 2 (stable)
        x0, v0 = Fraction(3), Fraction(1)
        e0 = mech_energy(omega, x0, v0)
        xe, ve = euler_step(omega, h, x0, v0)
        self.assertEqual(mech_energy(omega, xe, ve), (1 + (omega * h) ** 2) * e0)

        h0 = verlet_shadow_hamiltonian(omega, h, x0, v0)
        x, v = x0, v0
        for _ in range(10):
            x, v = verlet_step(omega, h, x, v)
            self.assertEqual(verlet_shadow_hamiltonian(omega, h, x, v), h0)

    def test_langevin_fdt_and_validation(self) -> None:
        sig2 = langevin_fdt_noise_var(Fraction(4, 5), Fraction(5))
        self.assertEqual(sig2, Fraction(9, 5))
        self.assertEqual(Fraction(16, 25) * Fraction(5) + sig2, Fraction(5))

        with self.assertRaises(ValueError):
            euler_step(Fraction(0), Fraction(1), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            verlet_step(Fraction(1), Fraction(0), Fraction(1), Fraction(0))
        with self.assertRaises(ValueError):
            langevin_fdt_noise_var(Fraction(1), Fraction(1))


if __name__ == "__main__":
    unittest.main()
