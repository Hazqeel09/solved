"""Exact rational and float certificates for structural metric barriers.

Scores of a fixed per-residue deviation profile (one superposition, free d0), not the published
TM-score / GDT definitions: sandwich bounds relating TM-score, GDT-TS, cutoff fractions and MSD,
single-outlier decoupling, and an RMSD-vs-TM/GDT conflict example.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class StructuralMetricCertificate:
    """Exact rational comparison of MSD, TM-score, cutoff fractions, and GDT-TS."""

    length: int
    d0_sq: Fraction
    msd: Fraction
    tm_score: Fraction
    tm_jensen_lower: Fraction
    gdt_ts: Fraction
    gdt_markov_lower: Fraction
    cutoff_fractions: tuple[tuple[Fraction, Fraction], ...]


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def tm_score_exact(distances: Sequence[int | Fraction], d0: int | Fraction) -> Fraction:
    """Return exact rational TM-score `(1/L) * sum_i 1 / (1 + (d_i / d0)^2)`."""
    if not distances:
        raise ValueError("distances must be non-empty")
    d0_f = _as_fraction(d0)
    if d0_f <= 0:
        raise ValueError("d0 must be positive")
    d0_sq = d0_f * d0_f
    total = Fraction(0)
    for d in distances:
        df = _as_fraction(d)
        if df < 0:
            raise ValueError("distances must be non-negative")
        total += Fraction(1, 1) / (1 + (df * df) / d0_sq)
    return total / len(distances)


def msd_exact(distances: Sequence[int | Fraction]) -> Fraction:
    """Return exact rational mean-square deviation `RMSD^2`."""
    if not distances:
        raise ValueError("distances must be non-empty")
    total = Fraction(0)
    for d in distances:
        df = _as_fraction(d)
        if df < 0:
            raise ValueError("distances must be non-negative")
        total += df * df
    return total / len(distances)


def cutoff_fraction_exact(
    distances: Sequence[int | Fraction], threshold: int | Fraction
) -> Fraction:
    """Return exact fraction of entries with `d_i <= threshold`."""
    if not distances:
        raise ValueError("distances must be non-empty")
    t_f = _as_fraction(threshold)
    if t_f < 0:
        raise ValueError("threshold must be non-negative")
    count = 0
    for d in distances:
        df = _as_fraction(d)
        if df < 0:
            raise ValueError("distances must be non-negative")
        if df <= t_f:
            count += 1
    return Fraction(count, len(distances))


def gdt_ts_exact(distances: Sequence[int | Fraction]) -> Fraction:
    """Return exact four-threshold GDT-TS at cutoffs 1, 2, 4, 8."""
    cutoffs = (Fraction(1), Fraction(2), Fraction(4), Fraction(8))
    return sum(cutoff_fraction_exact(distances, c) for c in cutoffs) / 4


def tm_cutoff_sandwich_exact(
    distances: Sequence[int | Fraction],
    d0: int | Fraction,
    threshold: int | Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    """Return `(lower, tm_score, upper)` for the exact cutoff-fraction TM sandwich."""
    d0_f = _as_fraction(d0)
    t_f = _as_fraction(threshold)
    if d0_f <= 0:
        raise ValueError("d0 must be positive")
    if t_f < 0:
        raise ValueError("threshold must be non-negative")
    f_le = cutoff_fraction_exact(distances, t_f)
    denom = 1 + (t_f * t_f) / (d0_f * d0_f)
    lower = f_le / denom
    upper = f_le + (1 - f_le) / denom
    tm = tm_score_exact(distances, d0_f)
    return lower, tm, upper


def gdt_tm_layer_cake_bounds_exact(
    distances: Sequence[int | Fraction], d0: int | Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return `(lower, tm_score, upper)` for the exact 4-threshold GDT-to-TM bridge."""
    d0_f = _as_fraction(d0)
    if d0_f <= 0:
        raise ValueError("d0 must be positive")
    d0_sq = d0_f * d0_f

    def w(t: int) -> Fraction:
        return Fraction(1, 1) / (1 + Fraction(t * t) / d0_sq)

    f1 = cutoff_fraction_exact(distances, 1)
    f2 = cutoff_fraction_exact(distances, 2)
    f4 = cutoff_fraction_exact(distances, 4)
    f8 = cutoff_fraction_exact(distances, 8)
    lower = f1 * w(1) + (f2 - f1) * w(2) + (f4 - f2) * w(4) + (f8 - f4) * w(8)
    upper = f1 + (f2 - f1) * w(1) + (f4 - f2) * w(2) + (f8 - f4) * w(4) + (1 - f8) * w(8)
    return lower, tm_score_exact(distances, d0_f), upper


def structural_metric_certificate(
    distances: Sequence[int | Fraction], d0: int | Fraction
) -> StructuralMetricCertificate:
    """Compute exact rational structural metric certificate and bounds."""
    d0_f = _as_fraction(d0)
    if d0_f <= 0:
        raise ValueError("d0 must be positive")
    msd_val = msd_exact(distances)
    tm_val = tm_score_exact(distances, d0_f)
    d0_sq = d0_f * d0_f
    tm_jensen = Fraction(1, 1) / (1 + msd_val / d0_sq)
    gdt_val = gdt_ts_exact(distances)
    gdt_markov = 1 - Fraction(85, 256) * msd_val
    cutoffs = tuple(
        (Fraction(t), cutoff_fraction_exact(distances, Fraction(t))) for t in (1, 2, 4, 8)
    )
    return StructuralMetricCertificate(
        length=len(distances),
        d0_sq=d0_sq,
        msd=msd_val,
        tm_score=tm_val,
        tm_jensen_lower=tm_jensen,
        gdt_ts=gdt_val,
        gdt_markov_lower=gdt_markov,
        cutoff_fractions=cutoffs,
    )


def outlier_decoupling_witness(
    length: int, target_rmsd: int | Fraction, d0: int | Fraction
) -> StructuralMetricCertificate:
    """Construct exact single-outlier witness with `MSD >= target_rmsd^2`,
    `TM >= 1 - 1/L`, and `GDT_TS >= 1 - 1/L`."""
    if length < 2:
        raise ValueError("length must be at least 2")
    m_f = _as_fraction(target_rmsd)
    if m_f <= 0:
        raise ValueError("target_rmsd must be positive")
    # Choose integer-ceiling multiplier k so k^2 >= length, giving exact rational outlier
    k = math.isqrt(length)
    if k * k < length:
        k += 1
    outlier = m_f * k
    dists = [outlier] + [Fraction(0)] * (length - 1)
    return structural_metric_certificate(dists, d0)


def superposition_conflict_witness() -> tuple[
    StructuralMetricCertificate, StructuralMetricCertificate
]:
    """Return `(rmsd_optimal_cert, core_aligned_cert)` for the exact 4-point
    superposition conflict witness `r = (0, 0, 0, 12)` at `d0 = 1`."""
    r = (Fraction(0), Fraction(0), Fraction(0), Fraction(12))
    d_opt = [abs(x - 3) for x in r]
    d_core = [abs(x) for x in r]
    return (
        structural_metric_certificate(d_opt, Fraction(1)),
        structural_metric_certificate(d_core, Fraction(1)),
    )
