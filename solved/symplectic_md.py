"""Exact rational oracles for the harmonic oscillator x'' = -omega^2 x under explicit Euler and
Velocity-Verlet, and for the variance recursion of a discrete Ornstein-Uhlenbeck (Langevin) step.

Scope: the one-dimensional unit-mass harmonic oscillator only.
"""

from __future__ import annotations

from fractions import Fraction

Matrix = tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]


def _check(omega: Fraction, h: Fraction) -> None:
    if h <= 0 or omega <= 0:
        raise ValueError("omega and h must be positive")


def mech_energy(omega: Fraction, x: Fraction, v: Fraction) -> Fraction:
    """Mechanical energy (v^2 + omega^2 x^2) / 2."""
    return (v * v + omega * omega * x * x) / 2


def euler_step(omega: Fraction, h: Fraction, x: Fraction, v: Fraction) -> tuple[Fraction, Fraction]:
    """One explicit Euler step (x + h v, v - h omega^2 x)."""
    _check(omega, h)
    return x + h * v, v - h * omega * omega * x


def verlet_step(
    omega: Fraction, h: Fraction, x: Fraction, v: Fraction
) -> tuple[Fraction, Fraction]:
    """One Velocity-Verlet step in closed (matrix) form."""
    _check(omega, h)
    c = 1 - (omega * omega * h * h) / 2
    x_next = c * x + h * v
    v_next = -omega * omega * h * (1 - (omega * omega * h * h) / 4) * x + c * v
    return x_next, v_next


def verlet_step_force_form(
    omega: Fraction, h: Fraction, x: Fraction, v: Fraction
) -> tuple[Fraction, Fraction]:
    """Velocity-Verlet in its defining force form (independent of `verlet_step`):
    x' = x + h v + h^2 a / 2, a = -omega^2 x, a' = -omega^2 x', v' = v + h (a + a') / 2."""
    _check(omega, h)
    a = -omega * omega * x
    x_next = x + h * v + h * h * a / 2
    a_next = -omega * omega * x_next
    v_next = v + h * (a + a_next) / 2
    return x_next, v_next


def verlet_matrix(omega: Fraction, h: Fraction) -> Matrix:
    """The one-step Velocity-Verlet matrix M acting on (x, v)."""
    _check(omega, h)
    c = 1 - (omega * omega * h * h) / 2
    d = -omega * omega * h * (1 - (omega * omega * h * h) / 4)
    return ((c, h), (d, c))


def matrix_det(m: Matrix) -> Fraction:
    """Determinant of a 2x2 matrix."""
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def matrix_trace(m: Matrix) -> Fraction:
    """Trace of a 2x2 matrix."""
    return m[0][0] + m[1][1]


def verlet_shadow_hamiltonian(omega: Fraction, h: Fraction, x: Fraction, v: Fraction) -> Fraction:
    """Quadratic form v^2/2 + omega^2 (1 - omega^2 h^2 / 4) x^2 / 2 conserved by Velocity-Verlet."""
    return (
        Fraction(1, 2) * v * v + Fraction(1, 2) * omega * omega * (1 - (omega * h) ** 2 / 4) * x * x
    )


def langevin_fdt_noise_var(gamma: Fraction, thermal_vel_var: Fraction) -> Fraction:
    """Noise variance (1 - gamma^2) * (k_B T / m) that makes `s -> gamma^2 s + sigma^2` fix `s`."""
    if abs(gamma) >= 1 or thermal_vel_var <= 0:
        raise ValueError("require |gamma| < 1 and thermal_vel_var > 0")
    return (1 - gamma * gamma) * thermal_vel_var
