"""Exact evaluators for textbook group-testing facts (Dorfman 1943, Ungar 1960, counting bound).

Matches the Lean 4 module ``Formal.Stats.GroupTesting``:
- the counting bound C(n, d) <= 2^T on zero-error identification of d-subsets
- Dorfman two-stage cost 1/k + 1 - (1 - p)^k and the cutoff 1 - 3^(-1/3)
- the cost 1 + 3p - p^2 per pair of an adaptive pair procedure, which beats individual testing
  iff p < (3 - sqrt(5))/2 (the achievability half of Ungar 1960)
- a d-disjunct matrix verifier and a one-round Boolean OR decoder (Kautz and Singleton 1964)
- an elementary dilution-capped lower bound on the Dorfman cost
Also provides exhaustive dynamic-programming oracles over all adaptive strategies for tiny n.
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


def dorfman_cost_by_enumeration(k: int, p: Fraction) -> Fraction:
    """Dorfman expected tests per item, by enumerating all 2^k defect patterns of a pool.

    Independent of the closed form: a pool test is always spent; if any item is defective,
    each of the ``k`` items is tested individually.
    """
    if k < 2:
        raise ValueError("pool size k must be >= 2")
    if not (0 < p < 1):
        raise ValueError("prevalence p must lie strictly in (0, 1)")
    total = Fraction(0)
    for pattern in itertools.product((0, 1), repeat=k):
        weight = Fraction(1)
        for bit in pattern:
            weight *= p if bit else 1 - p
        total += weight * (1 + (k if any(pattern) else 0))
    return total / k


def _splits(configs: frozenset[int], n: int):
    """Yield (pos, neg) splits of a set of defect-pattern bitmasks by every pool bitmask."""
    for pool in range(1, 1 << n):
        pos = frozenset(c for c in configs if c & pool)
        if pos and len(pos) < len(configs):
            yield pos, configs - pos


def optimal_adaptive_expected_tests(n: int, p: Fraction) -> Fraction:
    """Exact minimum expected number of tests over ALL adaptive zero-error strategies.

    ``n`` items are defective independently with probability ``p``; a test reports whether a chosen
    pool contains a defective. Exhaustive dynamic programming over sets of consistent defect
    patterns (feasible for ``n <= 4``). Used as an independent oracle for the group-testing claims.
    """
    if not (1 <= n <= 4):
        raise ValueError("n must be between 1 and 4")
    if not (0 < p < 1):
        raise ValueError("prevalence p must lie strictly in (0, 1)")
    mass = {c: p ** bin(c).count("1") * (1 - p) ** (n - bin(c).count("1")) for c in range(1 << n)}
    memo: dict[frozenset[int], Fraction] = {}

    def solve(configs: frozenset[int]) -> Fraction:
        # returns sum over configs of mass * (expected number of further tests), unnormalized
        if len(configs) == 1:
            return Fraction(0)
        if configs in memo:
            return memo[configs]
        total = sum(mass[c] for c in configs)
        best = min(total + solve(pos) + solve(neg) for pos, neg in _splits(configs, n))
        memo[configs] = best
        return best

    return solve(frozenset(range(1 << n)))


def min_worst_case_adaptive_tests(n: int, d: int) -> int:
    """Exact minimum worst-case number of adaptive tests to identify a d-subset of n items.

    Exhaustive search over all adaptive pool strategies (feasible for ``n <= 5``).
    """
    if not (1 <= n <= 5) or not (0 <= d <= n):
        raise ValueError("require 1 <= n <= 5 and 0 <= d <= n")
    configs = frozenset(
        sum(1 << i for i in subset) for subset in itertools.combinations(range(n), d)
    )
    memo: dict[frozenset[int], int] = {}

    def solve(cfg: frozenset[int]) -> int:
        if len(cfg) <= 1:
            return 0
        if cfg in memo:
            return memo[cfg]
        best = min(1 + max(solve(pos), solve(neg)) for pos, neg in _splits(cfg, n))
        memo[cfg] = best
        return best

    return solve(configs)
