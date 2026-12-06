"""Mass-action reaction networks: Lyapunov function, flux inequality, steady-state uniqueness."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def pseudo_helmholtz_free_energy(c: Sequence[float], c_star: Sequence[float]) -> float:
    """Compute G(c, c*) = sum_i (c_i ln(c_i / c*_i) - c_i + c*_i)."""
    if not c or len(c) != len(c_star):
        raise ValueError("c and c_star must be non-empty of equal length")
    if any(x <= 0.0 for x in c) or any(x <= 0.0 for x in c_star):
        raise ValueError("all concentrations must be strictly positive")
    return sum(ci * math.log(ci / cs) - ci + cs for ci, cs in zip(c, c_star, strict=True))


def detailed_balance_dissipation(j_plus: float, j_minus: float) -> float:
    """Compute elementary entropy production (J+ - J-) ln(J+ / J-)."""
    if j_plus <= 0.0 or j_minus <= 0.0:
        raise ValueError("fluxes must be strictly positive")
    return (j_plus - j_minus) * math.log(j_plus / j_minus)


def complex_balanced_lyapunov_derivative(
    flux_matrix: Sequence[Sequence[float]], psi: Sequence[float]
) -> float:
    """Compute the flux sum_{a,b} J_{ab} exp(psi_a) (psi_b - psi_a) (<= 0 if balanced)."""
    m = len(psi)
    if m == 0 or len(flux_matrix) != m or any(len(row) != m for row in flux_matrix):
        raise ValueError("flux_matrix must be square matching psi length")
    for a in range(m):
        for b in range(m):
            if flux_matrix[a][b] < 0.0:
                raise ValueError("equilibrium fluxes must be nonnegative")
    return sum(
        flux_matrix[a][b] * math.exp(psi[a]) * (psi[b] - psi[a]) for a in range(m) for b in range(m)
    )


def verify_complex_balance(flux_matrix: Sequence[Sequence[Fraction]]) -> bool:
    """Exact rational check that row sums equal column sums for every complex."""
    m = len(flux_matrix)
    if m == 0 or any(len(row) != m for row in flux_matrix):
        raise ValueError("flux_matrix must be non-empty square")
    for a in range(m):
        out_flux = sum(flux_matrix[a][b] for b in range(m))
        in_flux = sum(flux_matrix[b][a] for b in range(m))
        if out_flux != in_flux:
            return False
    return True


def stoichiometric_conservation_drift(
    stoich: Sequence[Sequence[Fraction]],
    conservation_vec: Sequence[Fraction],
    fluxes: Sequence[Fraction],
) -> Fraction:
    """Exact rational inner product sum_i ell_i (sum_j S_{ij} v_j)."""
    n = len(stoich)
    if n == 0 or len(conservation_vec) != n:
        raise ValueError("stoich and conservation_vec dimensions must match")
    r = len(fluxes)
    if any(len(row) != r for row in stoich):
        raise ValueError("stoich columns must match fluxes length")
    return sum(
        conservation_vec[i] * sum(stoich[i][j] * fluxes[j] for j in range(r)) for i in range(n)
    )


def log_pairing(c1: Sequence[float], c2: Sequence[float]) -> float:
    """Compute sum_i (ln c1_i - ln c2_i) * (c1_i - c2_i); nonnegative, zero iff c1 == c2."""
    if not c1 or len(c1) != len(c2):
        raise ValueError("c1 and c2 must be non-empty of equal length")
    if any(x <= 0.0 for x in c1) or any(x <= 0.0 for x in c2):
        raise ValueError("all concentrations must be strictly positive")
    return sum((math.log(a) - math.log(b)) * (a - b) for a, b in zip(c1, c2, strict=True))


# ---------------------------------------------------------------------------
# Mass-action networks (Lean: monomial, massActionField, IsComplexBalanced,
# horn_jackson_lyapunov, complex_balanced_equilibrium_unique)
# ---------------------------------------------------------------------------

Number = float | Fraction


def _check_network(complexes: Sequence[Sequence[int]], rates: Sequence[Sequence[Number]]) -> None:
    m = len(complexes)
    if m == 0 or len({len(y) for y in complexes}) != 1 or len(complexes[0]) == 0:
        raise ValueError("complexes must be a non-empty rectangular integer matrix")
    if any(v < 0 or int(v) != v for y in complexes for v in y):
        raise ValueError("complex compositions must be non-negative integers")
    if len(rates) != m or any(len(row) != m for row in rates):
        raise ValueError("rates must be an m x m matrix")
    if any(v < 0 for row in rates for v in row):
        raise ValueError("rate constants must be non-negative")


def monomial(complex_y: Sequence[int], conc: Sequence[Number]) -> Number:
    """Mass-action monomial prod_j c_j ** Y_j (exact for Fraction concentrations)."""
    if len(complex_y) != len(conc):
        raise ValueError("composition and concentration lengths differ")
    out: Number = Fraction(1) if all(isinstance(x, Fraction) for x in conc) else 1.0
    for y, c in zip(complex_y, conc, strict=True):
        out = out * c**y
    return out


def mass_action_field(
    complexes: Sequence[Sequence[int]], rates: Sequence[Sequence[Number]], conc: Sequence[Number]
) -> list[Number]:
    """Vector field dc_i/dt = sum_{a,b} k_ab c^{Y_a} (Y_b,i - Y_a,i) of the mass-action ODE."""
    _check_network(complexes, rates)
    if len(conc) != len(complexes[0]):
        raise ValueError("concentration vector must have one entry per species")
    if any(c <= 0 for c in conc):
        raise ValueError("concentrations must be strictly positive")
    m, n = len(complexes), len(complexes[0])
    zero: Number = Fraction(0) if all(isinstance(x, Fraction) for x in conc) else 0.0
    field: list[Number] = [zero] * n
    for a in range(m):
        mon = monomial(complexes[a], conc)
        for b in range(m):
            flux = rates[a][b] * mon
            for i in range(n):
                field[i] = field[i] + flux * (complexes[b][i] - complexes[a][i])
    return field


def is_complex_balanced_state(
    complexes: Sequence[Sequence[int]],
    rates: Sequence[Sequence[Fraction]],
    conc: Sequence[Fraction],
) -> bool:
    """Exact check that at ``conc`` outflow equals inflow at every complex."""
    _check_network(complexes, rates)
    if any(c <= 0 for c in conc):
        raise ValueError("concentrations must be strictly positive")
    m = len(complexes)
    mons = [monomial(complexes[a], conc) for a in range(m)]
    return all(
        sum(rates[a][b] * mons[a] for b in range(m)) == sum(rates[b][a] * mons[b] for b in range(m))
        for a in range(m)
    )


def rk4_trajectory(
    complexes: Sequence[Sequence[int]],
    rates: Sequence[Sequence[float]],
    conc0: Sequence[float],
    dt: float,
    steps: int,
) -> list[list[float]]:
    """Classical RK4 integration of the mass-action ODE (floating point; sanity checks only)."""
    if dt <= 0.0 or steps < 0:
        raise ValueError("dt must be positive and steps non-negative")
    traj = [list(map(float, conc0))]

    def f(x: list[float]) -> list[float]:
        return [float(v) for v in mass_action_field(complexes, rates, x)]

    for _ in range(steps):
        x = traj[-1]
        k1 = f(x)
        k2 = f([xi + 0.5 * dt * ki for xi, ki in zip(x, k1, strict=True)])
        k3 = f([xi + 0.5 * dt * ki for xi, ki in zip(x, k2, strict=True)])
        k4 = f([xi + dt * ki for xi, ki in zip(x, k3, strict=True)])
        traj.append(
            [
                xi + dt / 6.0 * (a + 2 * b + 2 * c + d)
                for xi, a, b, c, d in zip(x, k1, k2, k3, k4, strict=True)
            ]
        )
    return traj
