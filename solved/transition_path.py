"""Exact rational and numerical certificates for Transition Path Theory & REMD barriers.

Covers discrete Dirichlet energy, exact committor solve and verification, Thomson dual
variational flux lower bounds, cut-set conductance upper bounds, clamping
contraction, and replica-exchange Bhattacharyya/Gaussian acceptance ceilings.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class TransitionPathCertificate:
    """Exact rational TPT certificate comparing Thomson lower, committor flux, and cut upper."""

    dirichlet_committor: Fraction
    thomson_flux_lower: Fraction
    cutset_conductance_upper: Fraction
    max_harmonic_residual: Fraction


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def _validate_conductances(
    c: Sequence[Sequence[int | Fraction]],
) -> list[list[Fraction]]:
    n = len(c)
    if n == 0:
        raise ValueError("conductance matrix must be non-empty")
    mat = [[_as_fraction(x) for x in row] for row in c]
    if any(len(row) != n for row in mat):
        raise ValueError("conductance matrix must be square")
    for i in range(n):
        for j in range(n):
            if mat[i][j] < 0:
                raise ValueError("conductances must be non-negative")
            if mat[i][j] != mat[j][i]:
                raise ValueError("conductance matrix must be symmetric")
    return mat


def dirichlet_energy_exact(
    conductances: Sequence[Sequence[int | Fraction]],
    potential: Sequence[int | Fraction],
) -> Fraction:
    """Return exact rational Dirichlet energy `(1/2) sum_{i,j} c_{ij} (q_i - q_j)^2`."""
    mat = _validate_conductances(conductances)
    n = len(mat)
    if len(potential) != n:
        raise ValueError("potential length must match matrix dimension")
    q = [_as_fraction(x) for x in potential]
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            diff = q[i] - q[j]
            total += mat[i][j] * diff * diff
    return total / 2


def thomson_flow_energy_exact(
    conductances: Sequence[Sequence[int | Fraction]],
    flow: Sequence[Sequence[int | Fraction]],
    set_a: Sequence[int],
    set_b: Sequence[int],
) -> tuple[Fraction, Fraction]:
    """Verify a unit divergence-free A->B flow and return `(flow_energy, flux_lower_bound)`."""
    mat = _validate_conductances(conductances)
    n = len(mat)
    f = [[_as_fraction(x) for x in row] for row in flow]
    if len(f) != n or any(len(row) != n for row in f):
        raise ValueError("flow matrix must match conductance dimension")
    a_set = set(set_a)
    b_set = set(set_b)
    if a_set & b_set:
        raise ValueError("sets A and B must be disjoint")
    for i in range(n):
        for j in range(n):
            if f[i][j] != -f[j][i]:
                raise ValueError("flow must be antisymmetric")
            if mat[i][j] == 0 and f[i][j] != 0:
                raise ValueError("flow must vanish on zero-conductance edges")
    for i in range(n):
        if i not in a_set and i not in b_set:
            div_i = sum((f[j][i] for j in range(n)), Fraction(0))
            if div_i != 0:
                raise ValueError(f"flow is not divergence-free at interior vertex {i}")
    inflow_b = sum((f[j][i] for i in b_set for j in range(n)), Fraction(0))
    if inflow_b != 1:
        raise ValueError(f"total inflow into B must equal 1, got {inflow_b}")
    energy = Fraction(0)
    for i in range(n):
        for j in range(n):
            if mat[i][j] > 0:
                energy += (f[i][j] * f[i][j]) / mat[i][j]
    energy /= 2
    if energy <= 0:
        raise ValueError("unit flow energy must be positive")
    return energy, Fraction(1, 1) / energy


def cutset_conductance_exact(
    conductances: Sequence[Sequence[int | Fraction]], cut_s: Sequence[int]
) -> Fraction:
    """Return exact boundary conductance `sum_{i in S, j not in S} c_{ij}`."""
    mat = _validate_conductances(conductances)
    n = len(mat)
    s_set = set(cut_s)
    if any(i < 0 or i >= n for i in s_set):
        raise ValueError("cut indices out of range")
    return sum(
        (mat[i][j] for i in s_set for j in range(n) if j not in s_set),
        Fraction(0),
    )


def verify_harmonic_committor_exact(
    conductances: Sequence[Sequence[int | Fraction]],
    committor: Sequence[int | Fraction],
    set_a: Sequence[int],
    set_b: Sequence[int],
) -> Fraction:
    """Verify boundary values and return maximum interior harmonic residual."""
    mat = _validate_conductances(conductances)
    n = len(mat)
    if len(committor) != n:
        raise ValueError("committor length must match matrix dimension")
    q = [_as_fraction(x) for x in committor]
    a_set = set(set_a)
    b_set = set(set_b)
    if a_set & b_set:
        raise ValueError("sets A and B must be disjoint")
    for i in a_set:
        if q[i] != 0:
            raise ValueError(f"committor must be 0 on A (vertex {i})")
    for i in b_set:
        if q[i] != 1:
            raise ValueError(f"committor must be 1 on B (vertex {i})")
    max_res = Fraction(0)
    for i in range(n):
        if i not in a_set and i not in b_set:
            res = abs(sum((mat[i][j] * (q[i] - q[j]) for j in range(n)), Fraction(0)))
            if res > max_res:
                max_res = res
    return max_res


def remd_gaussian_acceptance_ceiling(
    delta_beta: float, delta_mu: float, variance_sum: float
) -> float:
    """Return (floating point, not a certificate) the REMD acceptance ceiling
    `exp(-delta_beta * delta_mu / 2 + delta_beta^2 * variance_sum / 8)`."""
    if delta_beta < 0.0:
        raise ValueError("delta_beta must be non-negative")
    if variance_sum < 0.0:
        raise ValueError("variance_sum must be non-negative")
    return math.exp(-delta_beta * delta_mu / 2.0 + (delta_beta * delta_beta) * variance_sum / 8.0)


def reaches_boundary(
    conductances: Sequence[Sequence[int | Fraction]],
    set_a: Sequence[int],
    set_b: Sequence[int],
) -> bool:
    """Return True iff every vertex outside A u B reaches A u B through positive-conductance edges.

    This is the hypothesis `ReachesBoundary` of the Lean theorems `committor_unique`,
    `committor_exists` and `committor_bounds`.
    """
    mat = _validate_conductances(conductances)
    n = len(mat)
    boundary = set(set_a) | set(set_b)
    if any(i < 0 or i >= n for i in boundary):
        raise ValueError("boundary indices out of range")
    seen = set(boundary)
    stack = list(boundary)
    while stack:
        j = stack.pop()
        for i in range(n):
            if i not in seen and mat[i][j] > 0:
                seen.add(i)
                stack.append(i)
    return len(seen) == n


def solve_committor_exact(
    conductances: Sequence[Sequence[int | Fraction]],
    set_a: Sequence[int],
    set_b: Sequence[int],
) -> list[Fraction]:
    """Solve the discrete Dirichlet problem exactly (Gauss-Jordan over `Fraction`).

    Returns the unique `q` with `q = 0` on A, `q = 1` on B and
    `sum_j c_ij (q_i - q_j) = 0` at every other vertex.  Requires A, B disjoint and
    `reaches_boundary` (which makes the interior system non-singular).
    """
    mat = _validate_conductances(conductances)
    n = len(mat)
    a_set, b_set = set(set_a), set(set_b)
    if a_set & b_set:
        raise ValueError("sets A and B must be disjoint")
    if any(i < 0 or i >= n for i in a_set | b_set):
        raise ValueError("boundary indices out of range")
    if not reaches_boundary(mat, a_set, b_set):
        raise ValueError("some vertex does not reach A u B through positive conductances")
    interior = [i for i in range(n) if i not in a_set and i not in b_set]
    q = [Fraction(0)] * n
    for i in b_set:
        q[i] = Fraction(1)
    idx = {v: k for k, v in enumerate(interior)}
    m = len(interior)
    # (sum_j c_ij) q_i - sum_{j interior} c_ij q_j = sum_{j in B} c_ij
    aug = [[Fraction(0)] * (m + 1) for _ in range(m)]
    for v in interior:
        r = idx[v]
        aug[r][r] += sum(mat[v], Fraction(0))
        for j in range(n):
            if j in idx:
                aug[r][idx[j]] -= mat[v][j]
            elif j in b_set:
                aug[r][m] += mat[v][j]
    for col in range(m):
        piv = next(r for r in range(col, m) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    for v in interior:
        q[v] = aug[idx[v]][m]
    return q


def committor_flow_exact(
    conductances: Sequence[Sequence[int | Fraction]],
    committor: Sequence[int | Fraction],
    set_a: Sequence[int],
    set_b: Sequence[int],
) -> list[list[Fraction]]:
    """Return the unit flow `f_ij = c_ij (q_j - q_i) / E(q)` induced by a committor.

    Raises ValueError when `E(q) = 0` (no positive-conductance path from A to B).
    """
    mat = _validate_conductances(conductances)
    verify_harmonic_committor_exact(mat, committor, set_a, set_b)
    q = [_as_fraction(x) for x in committor]
    energy = dirichlet_energy_exact(mat, q)
    if energy == 0:
        raise ValueError("committor energy is zero: A and B are not connected")
    n = len(mat)
    return [[mat[i][j] * (q[j] - q[i]) / energy for j in range(n)] for i in range(n)]
