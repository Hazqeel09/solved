"""Exact spectral graph Laplacian, Easy/Hard Cheeger bounds, and edge monotonicity."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence


def _validate_symmetric_weights(weights: Sequence[Sequence[Fraction]]) -> int:
    n = len(weights)
    if n == 0 or any(len(row) != n for row in weights):
        raise ValueError("weights must be a non-empty square matrix")
    for i in range(n):
        for j in range(n):
            if weights[i][j] < 0:
                raise ValueError("edge weights must be non-negative")
            if weights[i][j] != weights[j][i]:
                raise ValueError("edge weight matrix must be symmetric")
    return n


def laplacian_energy(
    weights: Sequence[Sequence[Fraction]], x: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Compute exact (x^T L x, (1/2) sum_{i,j} w_{ij} (x_i - x_j)^2)."""
    n = _validate_symmetric_weights(weights)
    if len(x) != n:
        raise ValueError("x must match matrix dimension")
    quad = sum(x[i] * sum(weights[i][j] * (x[i] - x[j]) for j in range(n)) for i in range(n))
    half_diff = sum(weights[i][j] * (x[i] - x[j]) ** 2 for i in range(n) for j in range(n)) / 2
    return quad, half_diff


def degree_vector(weights: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    """Exact vertex degrees d_i = sum_j w_{ij}."""
    n = _validate_symmetric_weights(weights)
    return [sum(weights[i][j] for j in range(n)) for i in range(n)]


def cut_conductance_rayleigh(
    weights: Sequence[Sequence[Fraction]], subset: set[int]
) -> dict[str, Fraction]:
    """Exact Easy Cheeger cut indicator, Rayleigh quotient, and 2*phi(S) bound."""
    n = _validate_symmetric_weights(weights)
    if not subset or len(subset) >= n or any(i < 0 or i >= n for i in subset):
        raise ValueError("subset must be a proper non-empty subset of vertices")
    deg = degree_vector(weights)
    comp = set(range(n)) - subset
    vol_s = sum(deg[i] for i in subset)
    vol_sc = sum(deg[i] for i in comp)
    if vol_s <= 0 or vol_sc <= 0:
        raise ValueError("both sides of the cut must have positive volume")
    cut_s = sum(weights[i][j] for i in subset for j in comp)
    x_s = [Fraction(1, 1) / vol_s if i in subset else -Fraction(1, 1) / vol_sc for i in range(n)]
    _, energy = laplacian_energy(weights, x_s)
    denom = sum(deg[i] * x_s[i] * x_s[i] for i in range(n))
    orth = sum(deg[i] * x_s[i] for i in range(n))
    phi = cut_s / min(vol_s, vol_sc)
    return {
        "orth": orth,
        "rayleigh": energy / denom,
        "exact_formula": cut_s * (Fraction(1, 1) / vol_s + Fraction(1, 1) / vol_sc),
        "conductance": phi,
        "easy_cheeger_bound": 2 * phi,
    }


def normalized_rayleigh_quotient(
    weights: Sequence[Sequence[Fraction]], x: Sequence[Fraction]
) -> Fraction:
    """Exact normalized Rayleigh quotient E(x) / sum_i d_i x_i^2."""
    n = _validate_symmetric_weights(weights)
    if len(x) != n:
        raise ValueError("x must match matrix dimension")
    deg = degree_vector(weights)
    denom = sum(deg[i] * x[i] * x[i] for i in range(n))
    if denom <= 0:
        raise ValueError("degree-weighted norm must be strictly positive")
    _, energy = laplacian_energy(weights, x)
    return energy / denom


def min_sweep_conductance(
    weights: Sequence[Sequence[Fraction]], f: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """For nonincreasing f >= 0 with f[-1] = 0, return (min_prefix_phi, rayleigh_quotient)."""
    n = _validate_symmetric_weights(weights)
    if n < 2 or len(f) != n:
        raise ValueError("n must be >= 2 and f must match matrix dimension")
    if f[-1] != 0 or any(v < 0 for v in f) or any(f[i] < f[i + 1] for i in range(n - 1)):
        raise ValueError("f must be nonnegative, nonincreasing, and end at 0")
    deg = degree_vector(weights)
    phis: list[Fraction] = []
    for k in range(n - 1):
        vol_k = sum(deg[i] for i in range(k + 1))
        if vol_k <= 0:
            raise ValueError("prefix volume must be positive")
        cut_k = sum(weights[i][j] for i in range(k + 1) for j in range(k + 1, n))
        phis.append(cut_k / vol_k)
    return min(phis), normalized_rayleigh_quotient(weights, f)
