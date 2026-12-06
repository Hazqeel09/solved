"""Antiviral R0 clearance, SIR peak, Michaelis-Menten exposure and the Moran chain."""

from __future__ import annotations

import math
from fractions import Fraction


def antiviral_critical_efficacy(r0: Fraction) -> Fraction:
    """Exact critical efficacy threshold 1 - 1/R0 required for (1 - eps) R0 < 1."""
    if r0 <= 0:
        raise ValueError("r0 must be strictly positive")
    return 1 - Fraction(1, 1) / r0


def dual_inhibitor_efficacy(eps1: Fraction, eps2: Fraction) -> Fraction:
    """Exact Bliss-independent combined efficacy 1 - (1 - eps1)(1 - eps2)."""
    if not (0 < eps1 < 1) or not (0 < eps2 < 1):
        raise ValueError("efficacies must lie strictly in (0, 1)")
    return 1 - (1 - eps1) * (1 - eps2)


def sir_peak_infected(t0: float, i0: float, r0: float) -> float:
    """Exact Kermack-McKendrick peak infected ceiling T0 + I0 - (T0 / R0)(1 + ln R0)."""
    if t0 <= 0.0 or r0 <= 0.0 or i0 < 0.0:
        raise ValueError("t0, r0 must be positive and i0 non-negative")
    return t0 + i0 - (t0 / r0) * (1.0 + math.log(r0))


def michaelis_menten_auc(vmax: Fraction, km: Fraction, c0: Fraction) -> Fraction:
    """Exact closed-form nonlinear Michaelis-Menten AUC = (C0 / Vmax) * (Km + C0 / 2)."""
    if vmax <= 0 or km <= 0 or c0 <= 0:
        raise ValueError("vmax, km, and c0 must be strictly positive")
    return (c0 / vmax) * (km + c0 / 2)


def mm_superproportional_excess(vmax: Fraction, c0: Fraction, alpha: Fraction) -> Fraction:
    """Exact excess AUC(alpha * C0) - alpha * AUC(C0) = alpha*(alpha - 1)*C0^2 / (2 * Vmax)."""
    if vmax <= 0 or c0 <= 0 or alpha <= 1:
        raise ValueError("vmax, c0 must be positive and alpha > 1")
    return (alpha * (alpha - 1) * c0 * c0) / (2 * vmax)


def moran_fixation_probability(r: Fraction, pop_size: int, initial_mutants: int) -> Fraction:
    """Exact rational Moran birth-death fixation probability rho_i(r, N)."""
    if pop_size <= 0 or initial_mutants < 0 or initial_mutants > pop_size:
        raise ValueError("must satisfy pop_size > 0 and 0 <= initial_mutants <= pop_size")
    if r <= 0:
        raise ValueError("relative fitness r must be strictly positive")
    if r == 1:
        return Fraction(initial_mutants, pop_size)
    inv_r = Fraction(1, 1) / r
    return (1 - inv_r**initial_mutants) / (1 - inv_r**pop_size)


# ---------------------------------------------------------------------------
# Moran chain (Lean: moranUp, moranDown, MoranFirstStep, moran_fixation_unique)
# ---------------------------------------------------------------------------


def moran_up(r: Fraction, pop_size: int, i: int) -> Fraction:
    """P(i -> i + 1) in one Moran step: r i (N - i) / ((r i + N - i) N)."""
    _check_moran_state(r, pop_size, i)
    if i in (0, pop_size):
        return Fraction(0)
    return r * i * (pop_size - i) / ((r * i + pop_size - i) * pop_size)


def moran_down(r: Fraction, pop_size: int, i: int) -> Fraction:
    """P(i -> i - 1) in one Moran step: (N - i) i / ((r i + N - i) N)."""
    _check_moran_state(r, pop_size, i)
    if i in (0, pop_size):
        return Fraction(0)
    return Fraction(pop_size - i) * i / ((r * i + pop_size - i) * pop_size)


def _check_moran_state(r: Fraction, pop_size: int, i: int) -> None:
    if pop_size <= 0 or not 0 <= i <= pop_size:
        raise ValueError("must satisfy pop_size > 0 and 0 <= i <= pop_size")
    if r <= 0:
        raise ValueError("relative fitness r must be strictly positive")


def moran_fixation_by_linear_solve(r: Fraction, pop_size: int) -> list[Fraction]:
    """Fixation probabilities obtained by exactly solving the chain's first-step equations.

    Unknowns x_1..x_{N-1} solve ``x_i = up x_{i+1} + down x_{i-1} + (1 - up - down) x_i`` with
    ``x_0 = 0`` and ``x_N = 1``; Gauss-Jordan elimination over ``Fraction``. This does not use
    the closed form in ``moran_fixation_probability``.
    """
    _check_moran_state(r, pop_size, 0)
    n_int = pop_size - 1
    if n_int == 0:
        return [Fraction(0), Fraction(1)]
    # (up + down) x_i - up x_{i+1} - down x_{i-1} = 0
    mat = [[Fraction(0)] * (n_int + 1) for _ in range(n_int)]
    for row, i in enumerate(range(1, pop_size)):
        up, down = moran_up(r, pop_size, i), moran_down(r, pop_size, i)
        mat[row][row] = up + down
        if i + 1 < pop_size:
            mat[row][row + 1] -= up
        else:
            mat[row][n_int] += up  # x_N = 1 moves to the right-hand side
        if i - 1 >= 1:
            mat[row][row - 1] -= down
    for col in range(n_int):
        pivot = next(k for k in range(col, n_int) if mat[k][col] != 0)
        mat[col], mat[pivot] = mat[pivot], mat[col]
        scale = mat[col][col]
        mat[col] = [v / scale for v in mat[col]]
        for k in range(n_int):
            if k != col and mat[k][col] != 0:
                factor = mat[k][col]
                mat[k] = [a - factor * b for a, b in zip(mat[k], mat[col], strict=True)]
    return [Fraction(0), *[mat[k][n_int] for k in range(n_int)], Fraction(1)]


def sir_rk4(
    beta: float, gamma: float, s0: float, i0: float, dt: float, steps: int
) -> list[tuple[float, float]]:
    """RK4 integration of S' = -beta S I, I' = beta S I - gamma I (floating point sanity oracle)."""
    if beta <= 0.0 or gamma <= 0.0 or s0 <= 0.0 or i0 < 0.0 or dt <= 0.0 or steps < 0:
        raise ValueError("beta, gamma, s0, dt must be positive; i0 and steps non-negative")

    def f(s: float, i: float) -> tuple[float, float]:
        return -beta * s * i, beta * s * i - gamma * i

    out = [(s0, i0)]
    for _ in range(steps):
        s, i = out[-1]
        k1 = f(s, i)
        k2 = f(s + 0.5 * dt * k1[0], i + 0.5 * dt * k1[1])
        k3 = f(s + 0.5 * dt * k2[0], i + 0.5 * dt * k2[1])
        k4 = f(s + dt * k3[0], i + dt * k3[1])
        out.append(
            (
                s + dt / 6.0 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]),
                i + dt / 6.0 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]),
            )
        )
    return out


def michaelis_menten_rk4(vmax: float, km: float, c0: float, dt: float, steps: int) -> list[float]:
    """RK4 integration of C' = -Vmax C / (Km + C) (floating point sanity oracle)."""
    if vmax <= 0.0 or km <= 0.0 or c0 <= 0.0 or dt <= 0.0 or steps < 0:
        raise ValueError("vmax, km, c0, dt must be positive and steps non-negative")

    def f(c: float) -> float:
        return -vmax * c / (km + c)

    out = [c0]
    for _ in range(steps):
        c = out[-1]
        k1 = f(c)
        k2 = f(c + 0.5 * dt * k1)
        k3 = f(c + 0.5 * dt * k2)
        k4 = f(c + dt * k3)
        out.append(max(c + dt / 6.0 * (k1 + 2 * k2 + 2 * k3 + k4), 0.0))
    return out
