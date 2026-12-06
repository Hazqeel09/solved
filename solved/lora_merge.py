"""Exact rational oracles for low-rank adapter compression, task merging, and SVD truncation."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def lora_compression_ratio(m: int, n: int, r: int) -> tuple[Fraction, bool]:
    """Return (r(m+n)/(mn), strictly_compressed) for positive dimensions m, n and rank r."""
    if m <= 0 or n <= 0 or r <= 0:
        raise ValueError("m, n, r must be positive integers")
    ratio = Fraction(r * (m + n), m * n)
    return ratio, r * (m + n) < m * n


def task_vector_sum_decomp(
    deltas: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (||sum Delta_i||^2, sum ||Delta_i||^2, sum_{i != j} <Delta_i, Delta_j>)."""
    if len(deltas) == 0 or len(deltas[0]) == 0:
        raise ValueError("deltas must be non-empty vectors")
    dim = len(deltas[0])
    if any(len(v) != dim for v in deltas):
        raise ValueError("all task vectors must share dimension")
    summed = [sum((v[c] for v in deltas), Fraction(0)) for c in range(dim)]
    total_sq = sum((x * x for x in summed), Fraction(0))
    diag_sq = sum((sum((x * x for x in v), Fraction(0)) for v in deltas), Fraction(0))
    cross = Fraction(0)
    for i, vi in enumerate(deltas):
        for j, vj in enumerate(deltas):
            if i != j:
                cross += sum((a * b for a, b in zip(vi, vj, strict=True)), Fraction(0))
    return total_sq, diag_sq, cross


def svd_tail_envelope(
    singular_values: Sequence[Fraction], rank: int
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (lower bound sigma_r^2, exact tail sum_{i>=r} sigma_i^2, upper bound (d-r) sigma_r^2)."""
    d = len(singular_values)
    if d == 0 or not (0 <= rank < d):
        raise ValueError("rank must satisfy 0 <= rank < len(singular_values)")
    if any(s < 0 for s in singular_values):
        raise ValueError("singular values must be nonnegative")
    if any(singular_values[i] < singular_values[i + 1] for i in range(d - 1)):
        raise ValueError("singular values must be sorted in nonincreasing order")
    sr_sq = singular_values[rank] ** 2
    tail = sum((s * s for s in singular_values[rank:]), Fraction(0))
    upper = Fraction(d - rank) * sr_sq
    return sr_sq, tail, upper


def sign_conflict_energy_loss(d1: Fraction, d2: Fraction) -> tuple[Fraction, Fraction]:
    """Return (avg magnitude |(d1+d2)/2|, exact cancellation loss (d1-d2)^2/4) for opposing signs."""
    if not (d1 > 0 and d2 < 0):
        raise ValueError("expected opposing signs: d1 > 0 and d2 < 0")
    avg_mag = abs((d1 + d2) / 2)
    loss = (d1 - d2) ** 2 / 4
    return avg_mag, loss


def matmul(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    """Exact product of rational matrices (rows x inner) @ (inner x cols)."""
    if not a or not b or len(a[0]) != len(b):
        raise ValueError("incompatible shapes")
    return [
        [sum((a[i][k] * b[k][j] for k in range(len(b))), Fraction(0)) for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def frobenius_sq_error(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> Fraction:
    """Exact squared Frobenius distance sum (a_ij - b_ij)^2."""
    if len(a) != len(b) or any(len(x) != len(y) for x, y in zip(a, b, strict=True)):
        raise ValueError("shape mismatch")
    return sum(
        ((x - y) ** 2 for ra, rb in zip(a, b, strict=True) for x, y in zip(ra, rb, strict=True)),
        Fraction(0),
    )


def diagonal_tail_floor(diag: Sequence[Fraction], rank: int) -> Fraction:
    """sum_{j >= rank} sigma_j^2 for A = diag(diag) with |diag| sorted nonincreasing.

    For a diagonal matrix the singular values are |diag_i|; this is the Eckart-Young floor for
    rank-`rank` approximations (valid only when the entries are sorted by absolute value).
    """
    mags = [abs(x) for x in diag]
    if any(mags[i] < mags[i + 1] for i in range(len(mags) - 1)):
        raise ValueError("diagonal must be sorted by nonincreasing absolute value")
    if not 0 <= rank <= len(mags):
        raise ValueError("rank out of range")
    return sum((x * x for x in mags[rank:]), Fraction(0))
