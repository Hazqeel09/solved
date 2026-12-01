"""Exact Horn-Jackson Lyapunov dissipation, detailed balance, and Birch uniqueness."""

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
    """Compute exact Horn-Jackson Lyapunov derivative sum_{a,b} J_{ab} exp(psi_a) (psi_b - psi_a)."""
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


def birch_inner_product(c1: Sequence[float], c2: Sequence[float]) -> float:
    """Compute sum_i (ln c1_i - ln c2_i) * (c1_i - c2_i) >= 0."""
    if not c1 or len(c1) != len(c2):
        raise ValueError("c1 and c2 must be non-empty of equal length")
    if any(x <= 0.0 for x in c1) or any(x <= 0.0 for x in c2):
        raise ValueError("all concentrations must be strictly positive")
    return sum((math.log(a) - math.log(b)) * (a - b) for a, b in zip(c1, c2, strict=True))
