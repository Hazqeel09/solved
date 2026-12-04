"""Exact rational oracles for symplectic Velocity-Verlet vs. explicit Euler and Langevin FDT."""

from __future__ import annotations

from fractions import Fraction


def mech_energy(omega: Fraction, x: Fraction, v: Fraction) -> Fraction:
    """Exact harmonic oscillator mechanical energy (v^2 + omega^2 x^2) / 2."""
    return (v * v + omega * omega * x * x) / 2


def euler_step(omega: Fraction, h: Fraction, x: Fraction, v: Fraction) -> tuple[Fraction, Fraction]:
    """Single explicit forward Euler step (x + h v, v - h omega^2 x)."""
    if h <= 0 or omega <= 0:
        raise ValueError("omega and h must be positive")
    return x + h * v, v - h * omega * omega * x


def verlet_step(
    omega: Fraction, h: Fraction, x: Fraction, v: Fraction
) -> tuple[Fraction, Fraction]:
    """Single Velocity-Verlet step for harmonic oscillator."""
    if h <= 0 or omega <= 0:
        raise ValueError("omega and h must be positive")
    c = 1 - (omega * omega * h * h) / 2
    x_next = c * x + h * v
    v_next = -omega * omega * h * (1 - (omega * omega * h * h) / 4) * x + c * v
    return x_next, v_next


def verlet_shadow_hamiltonian(omega: Fraction, h: Fraction, x: Fraction, v: Fraction) -> Fraction:
    """Exact modified shadow Hamiltonian conserved identically by Velocity-Verlet."""
    return (
        Fraction(1, 2) * v * v + Fraction(1, 2) * omega * omega * (1 - (omega * h) ** 2 / 4) * x * x
    )


def langevin_fdt_noise_var(gamma: Fraction, thermal_vel_var: Fraction) -> Fraction:
    """Exact discrete Langevin FDT noise variance (1 - gamma^2) * (k_B T / m)."""
    if abs(gamma) >= 1 or thermal_vel_var <= 0:
        raise ValueError("require |gamma| < 1 and thermal_vel_var > 0")
    return (1 - gamma * gamma) * thermal_vel_var
