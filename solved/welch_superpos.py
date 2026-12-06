"""Exact rational oracles for the Welch coherence bound, simplex attainment, the Gershgorin frame bound, and the coherence capacity ceiling."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def welch_bound_sq(dim: int, num_vectors: int) -> Fraction:
    """Squared Welch coherence lower bound (n - d) / (d * (n - 1))."""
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
    """Welch capacity ceiling d * (1 - mu^2) / (1 - d * mu^2) when d * mu^2 < 1."""
    if dim < 1 or mu_sq < 0 or dim * mu_sq >= 1:
        raise ValueError("require dim >= 1, mu_sq >= 0, and dim * mu_sq < 1")
    return Fraction(dim) * (1 - mu_sq) / (1 - dim * mu_sq)


def is_unit(vector: Sequence[Fraction]) -> bool:
    """Exact test that a rational vector has Euclidean norm 1."""
    return sum((x * x for x in vector), Fraction(0)) == 1


def rational_unit_vector(params: Sequence[Fraction]) -> list[Fraction]:
    """Rational point of the unit sphere S^{m} in Q^{m+1} (inverse stereographic projection).

    ``params`` in Q^m gives ``(2 t, |t|^2 - 1) / (|t|^2 + 1)``. Used to generate exact
    unit vectors for property tests.
    """
    if len(params) == 0:
        raise ValueError("params must be non-empty")
    t2 = sum((t * t for t in params), Fraction(0))
    return [2 * t / (t2 + 1) for t in params] + [(t2 - 1) / (t2 + 1)]


def regular_simplex_gram(dim: int) -> list[list[Fraction]]:
    """Gram matrix of d+1 unit vectors in R^d with pairwise inner product -1/d."""
    if dim < 1:
        raise ValueError("dim must be >= 1")
    n = dim + 1
    return [[Fraction(1) if i == j else Fraction(-1, dim) for j in range(n)] for i in range(n)]


def gram_off_diagonal_squares(gram: Sequence[Sequence[Fraction]]) -> tuple[Fraction, Fraction]:
    """Return (sum of squared off-diagonal entries, max squared off-diagonal entry)."""
    n = len(gram)
    if n < 2 or any(len(row) != n for row in gram):
        raise ValueError("gram must be a square matrix of size >= 2")
    total = Fraction(0)
    biggest = Fraction(0)
    for i in range(n):
        for j in range(n):
            if i != j:
                sq = gram[i][j] * gram[i][j]
                total += sq
                biggest = max(biggest, sq)
    return total, biggest


def coherence_frame_bound(
    vectors: Sequence[Sequence[Fraction]], coeffs: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Return ((1 - (k-1) mu) * sum x_i^2, ||sum x_i v_i||^2) for unit vectors, mu = max |<vi,vj>|."""
    k = len(vectors)
    if k < 1 or len(coeffs) != k:
        raise ValueError("need k >= 1 vectors and k coefficients")
    if any(not is_unit(v) for v in vectors):
        raise ValueError("vectors must be unit vectors")
    dim = len(vectors[0])
    mu = Fraction(0)
    for i in range(k):
        for j in range(k):
            if i != j:
                ip = sum((a * b for a, b in zip(vectors[i], vectors[j], strict=True)), Fraction(0))
                mu = max(mu, abs(ip))
    combo = [sum((coeffs[i] * vectors[i][c] for i in range(k)), Fraction(0)) for c in range(dim)]
    norm_sq = sum((x * x for x in combo), Fraction(0))
    bound = (1 - (k - 1) * mu) * sum((x * x for x in coeffs), Fraction(0))
    return bound, norm_sq
