"""Exact rational oracles for Welch coherence lower bounds, sparse spark, and SAE capacity."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def welch_bound_sq(dim: int, num_vectors: int) -> Fraction:
    """Exact squared Welch coherence lower bound (n - d) / (d * (n - 1))."""
    if dim < 1 or num_vectors < 2:
        raise ValueError("require dim >= 1 and num_vectors >= 2")
    return Fraction(num_vectors - dim, dim * (num_vectors - 1))


def gram_coherence_stats(vectors: Sequence[Sequence[Fraction]]) -> tuple[Fraction, Fraction]:
    """Return (off-diagonal squared Gram sum, max off-diagonal squared inner product)."""
    n = len(vectors)
    if n < 2 or len(vectors[0]) == 0:
        raise ValueError("require at least 2 non-empty vectors")
    d = len(vectors[0])
    if any(len(v) != d for v in vectors):
        raise ValueError("all vectors must share dimension")
    off_sum = Fraction(0)
    max_sq = Fraction(0)
    for i in range(n):
        for j in range(n):
            if i != j:
                ip = sum((a * b for a, b in zip(vectors[i], vectors[j], strict=True)), Fraction(0))
                sq = ip * ip
                off_sum += sq
                if sq > max_sq:
                    max_sq = sq
    return off_sum, max_sq


def max_features_under_coherence(dim: int, mu_sq: Fraction) -> Fraction:
    """Exact Welch capacity ceiling d * (1 - mu^2) / (1 - d * mu^2) when d * mu^2 < 1."""
    if dim < 1 or mu_sq < 0 or dim * mu_sq >= 1:
        raise ValueError("require dim >= 1, mu_sq >= 0, and dim * mu_sq < 1")
    return Fraction(dim) * (1 - mu_sq) / (1 - dim * mu_sq)
