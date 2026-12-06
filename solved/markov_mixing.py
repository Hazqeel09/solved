"""Exact oracles for finite reversible Markov chains: TV distance, Dirichlet form, bottleneck ratio.

All chain quantities use ``fractions.Fraction``.  A chain is a pair ``(P, pi)`` with ``P`` a
row-stochastic matrix (list of rows) and ``pi`` a strictly positive stationary distribution
satisfying detailed balance ``pi[i] * P[i][j] == pi[j] * P[j][i]``.
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations
from typing import Sequence

Matrix = Sequence[Sequence[Fraction]]


def validate_chain(P: Matrix, pi: Sequence[Fraction]) -> None:
    """Raise ValueError unless ``(P, pi)`` is a finite reversible chain with stationary law pi."""
    n = len(pi)
    if n == 0 or len(P) != n or any(len(row) != n for row in P):
        raise ValueError("P must be a square matrix matching pi")
    if any(p <= 0 for p in pi) or sum(pi, Fraction(0)) != 1:
        raise ValueError("pi must be strictly positive and sum to 1")
    for i in range(n):
        if any(x < 0 for x in P[i]) or sum(P[i], Fraction(0)) != 1:
            raise ValueError("P must be row-stochastic")
        for j in range(n):
            if pi[i] * P[i][j] != pi[j] * P[j][i]:
                raise ValueError("detailed balance fails")


def mat_mul(A: Matrix, B: Matrix) -> list[list[Fraction]]:
    """Exact matrix product."""
    n, k, m = len(A), len(B), len(B[0])
    if any(len(r) != k for r in A):
        raise ValueError("shape mismatch")
    return [
        [sum((A[i][q] * B[q][j] for q in range(k)), Fraction(0)) for j in range(m)]
        for i in range(n)
    ]


def mat_pow(P: Matrix, t: int) -> list[list[Fraction]]:
    """Exact ``P**t`` (``t >= 0``)."""
    if t < 0:
        raise ValueError("t must be nonnegative")
    n = len(P)
    out = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for _ in range(t):
        out = mat_mul(out, P)
    return out


def total_variation(P: Matrix, pi: Sequence[Fraction], x: int, t: int) -> Fraction:
    """Exact ``TV(P^t(x, .), pi) = 1/2 sum_y |P^t(x,y) - pi(y)|``."""
    validate_chain(P, pi)
    if not 0 <= x < len(pi):
        raise ValueError("start state out of range")
    row = mat_pow(P, t)[x]
    return sum((abs(r - p) for r, p in zip(row, pi)), Fraction(0)) / 2


def tv_and_chi_square(pi: Sequence[Fraction], mu: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    """Return (2*TV(mu, pi) = sum |mu_i - pi_i|, chi2 = sum pi_i (mu_i/pi_i - 1)^2)."""
    if not pi or len(pi) != len(mu):
        raise ValueError("nonempty equal-length distributions required")
    if any(p <= 0 for p in pi) or sum(pi, Fraction(0, 1)) != 1:
        raise ValueError("pi must be strictly positive and sum to 1")
    two_tv = sum((abs(m - p) for m, p in zip(mu, pi)), Fraction(0, 1))
    chi2 = sum((p * (m / p - 1) ** 2 for m, p in zip(mu, pi)), Fraction(0, 1))
    return two_tv, chi2


def inner_pi(pi: Sequence[Fraction], f: Sequence[Fraction], g: Sequence[Fraction]) -> Fraction:
    """``<f, g>_pi = sum pi_i f_i g_i``."""
    if not (len(pi) == len(f) == len(g)):
        raise ValueError("length mismatch")
    return sum((p * a * b for p, a, b in zip(pi, f, g)), Fraction(0))


def apply_chain(P: Matrix, f: Sequence[Fraction]) -> list[Fraction]:
    """``(P f)_i = sum_j P_ij f_j``."""
    if any(len(r) != len(f) for r in P):
        raise ValueError("length mismatch")
    return [sum((a * b for a, b in zip(row, f)), Fraction(0)) for row in P]


def dirichlet_form(P: Matrix, pi: Sequence[Fraction], f: Sequence[Fraction]) -> Fraction:
    """``E(f) = 1/2 sum_{i,j} pi_i P_ij (f_i - f_j)^2`` (equals ``<f,f> - <f,Pf>``)."""
    n = len(pi)
    return (
        sum((pi[i] * P[i][j] * (f[i] - f[j]) ** 2 for i in range(n) for j in range(n)), Fraction(0))
        / 2
    )


def bottleneck_ratio(P: Matrix, pi: Sequence[Fraction]) -> Fraction:
    """Brute-force ``Phi* = min_{0 < pi(S) <= 1/2} Q(S, S^c)/pi(S)`` over all subsets.

    Needs at least two states (otherwise no admissible set exists).
    """
    validate_chain(P, pi)
    n = len(pi)
    best: Fraction | None = None
    for size in range(1, n):
        for S in combinations(range(n), size):
            mass = sum((pi[i] for i in S), Fraction(0))
            if mass > Fraction(1, 2):
                continue
            Sc = [j for j in range(n) if j not in S]
            flow = sum((pi[i] * P[i][j] for i in S for j in Sc), Fraction(0))
            ratio = flow / mass
            if best is None or ratio < best:
                best = ratio
    if best is None:
        raise ValueError("no admissible set (need >= 2 states)")
    return best


def spectral_mixing_time_ceiling(gap_gamma: float, pi_min: float, eps: float) -> float:
    """Return ln(1 / (2 * eps * sqrt(pi_min))) / gamma (a float, not a certificate)."""
    if gap_gamma <= 0.0 or not (0.0 < pi_min <= 1.0) or eps <= 0.0:
        raise ValueError("require gap_gamma > 0, pi_min in (0, 1], eps > 0")
    return math.log(1.0 / (2.0 * eps * math.sqrt(pi_min))) / gap_gamma


def cheeger_relaxation_sandwich(conductance_phi: Fraction) -> tuple[Fraction, Fraction]:
    """Return ``(1 / (2 phi), 2 / phi^2)``, the relaxation-time bounds implied by Cheeger."""
    if conductance_phi <= 0 or conductance_phi > 1:
        raise ValueError("conductance_phi must lie in (0, 1]")
    return Fraction(1, 1) / (Fraction(2, 1) * conductance_phi), Fraction(2, 1) / (
        conductance_phi * conductance_phi
    )
