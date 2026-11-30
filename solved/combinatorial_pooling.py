"""Exact certificates and evaluators for combinatorial group testing and pooling barriers.

Matches the Lean 4 formalization in ``Formal.Stats.GroupTesting``:
- Exact information-theoretic counting and Shannon bit lower bound C(n, d) <= 2^T
- Exact Dorfman two-stage pooling cost, k = 3 integer optimality, and 1 - 3^(-1/3) cutoff wall
- Exact Ungar golden-ratio adaptive cutoff (3 - sqrt(5))/2 and strict separation from Dorfman
- Exact d-disjunct binary matrix verifier and one-round Boolean OR-decoder
- Exact assay-dilution pool-size cap and speedup ceiling
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction


def info_lower_bound_bits(n: int, d: int) -> float:
    """Exact Shannon lower bound log2(C(n, d)) on zero-error binary tests."""
    if n < 0 or d < 0 or d > n:
        raise ValueError("require 0 <= d <= n")
    return math.log2(math.comb(n, d))


def dorfman_cost_exact(k: int, p: Fraction) -> Fraction:
    """Exact rational Dorfman expected tests per item: 1/k + 1 - (1 - p)^k."""
    if k < 2:
        raise ValueError("pool size k must be >= 2")
    if not (0 < p < 1):
        raise ValueError("prevalence p must lie strictly in (0, 1)")
    return Fraction(1, k) + 1 - (1 - p) ** k


def adaptive_two_cost_exact(p: Fraction) -> Fraction:
    """Exact rational 2-item adaptive expected tests: 1 + 3p - p^2."""
    if not (0 < p < 1):
        raise ValueError("prevalence p must lie strictly in (0, 1)")
    return 1 + 3 * p - p**2


@dataclass(frozen=True)
class PoolingCutoffs:
    """Fundamental group-testing prevalence thresholds."""

    dorfman_cutoff: float
    ungar_cutoff: float


def pooling_cutoffs() -> PoolingCutoffs:
    """Return Dorfman (1 - 3^(-1/3)) and Ungar ((3 - sqrt(5))/2) prevalence cutoffs."""
    return PoolingCutoffs(
        dorfman_cutoff=1.0 - (3.0 ** (-1.0 / 3.0)),
        ungar_cutoff=(3.0 - math.sqrt(5.0)) / 2.0,
    )


def pool_outcome(matrix: list[list[bool]], defectives: set[int]) -> list[bool]:
    """Compute ideal Boolean OR pool outcomes for defective index set."""
    if not matrix or not matrix[0]:
        raise ValueError("matrix must be nonempty")
    return [any(row[i] for i in defectives) for row in matrix]


def or_decode(matrix: list[list[bool]], outcomes: list[bool]) -> set[int]:
    """One-round Boolean OR decoder: items whose every participating test is positive."""
    if not matrix or len(matrix) != len(outcomes):
        raise ValueError("matrix rows must match outcomes length")
    n = len(matrix[0])
    return {j for j in range(n) if all(outcomes[t] for t in range(len(matrix)) if matrix[t][j])}


def is_d_disjunct(matrix: list[list[bool]], d: int) -> bool:
    """Exact exhaustive verifier for whether a binary pooling matrix is d-disjunct."""
    if d < 0:
        raise ValueError("d must be >= 0")
    if not matrix or not matrix[0]:
        raise ValueError("matrix must be nonempty")
    n = len(matrix[0])
    t_count = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("matrix must be rectangular")
    for j in range(n):
        others = [i for i in range(n) if i != j]
        for size in range(min(d, len(others)) + 1):
            for subset in itertools.combinations(others, size):
                if not any(
                    matrix[t][j] and all(not matrix[t][i] for i in subset) for t in range(t_count)
                ):
                    return False
    return True


def dilution_pooling_floor_exact(k_max: int, p: Fraction) -> tuple[Fraction, Fraction]:
    """Exact dilution-constrained Dorfman cost lower floor (1/k_max + p) and speedup ceiling."""
    if k_max < 2:
        raise ValueError("k_max must be >= 2")
    if not (0 < p < 1):
        raise ValueError("prevalence p must lie strictly in (0, 1)")
    cost_floor = Fraction(1, k_max) + p
    return cost_floor, Fraction(1) / cost_floor
