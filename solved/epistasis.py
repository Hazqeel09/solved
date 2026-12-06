"""Exact rational Walsh-Hadamard epistasis, WT extrapolation penalty, and spectral ruggedness.

Matches the Lean 4 formalization in ``Formal.Biophysics.Epistasis``:
- Exact Walsh-Hadamard transform, Parseval identity, and additive-model L^2 floor
- Exact wild-type single-mutant extrapolation L^2 penalty (quadratic k^2 - k + 2 blowup)
- Exact Dirichlet edge energy E(f) = sum_S |S| f_hat(S)^2 and epistatic variance sandwich
- Spectral-Dirichlet sign-epistasis certificates (tightness not claimed)
- Multi-peak single-locus sign epistasis, 2-locus reciprocity, and Poelwijk's reciprocal-sign-epistasis theorem
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction


def _popcount(mask: int) -> int:
    return mask.bit_count()


def walsh_spin(mask: int, x: int) -> int:
    """Walsh character chi_mask(x) = (-1)^{popcount(mask & x)}."""
    return -1 if _popcount(mask & x) % 2 == 1 else 1


def walsh_transform_exact(L: int, values: list[Fraction]) -> list[Fraction]:
    """Compute exact normalized Walsh-Hadamard coefficients f_hat(S) for 0 <= S < 2^L."""
    if L < 0 or len(values) != (1 << L):
        raise ValueError("values must have length 2^L")
    n = 1 << L
    coeffs: list[Fraction] = []
    for s in range(n):
        total = sum(values[x] * walsh_spin(s, x) for x in range(n))
        coeffs.append(total / n)
    return coeffs


def wt_additive_predictor(L: int, values: list[Fraction]) -> list[Fraction]:
    """Compute wild-type single-mutant additive extrapolation g_WT(x) on {0,1}^L."""
    if L < 0 or len(values) != (1 << L):
        raise ValueError("values must have length 2^L")
    n = 1 << L
    f0 = values[0]
    effects = [values[1 << i] - f0 for i in range(L)]
    preds: list[Fraction] = []
    for x in range(n):
        val = f0
        for i in range(L):
            if (x >> i) & 1:
                val += effects[i]
        preds.append(val)
    return preds


@dataclass(frozen=True)
class EpistasisReport:
    """Exact rational spectral decomposition of a fitness landscape on {0,1}^L."""

    l2_norm_sq: Fraction
    total_var: Fraction
    additive_var: Fraction
    epistatic_var: Fraction
    dirichlet_energy: Fraction
    wt_mse: Fraction
    wt_bias_penalty: Fraction
    locus_influences: list[Fraction]
    strict_local_maxima: list[int]
    sign_epistatic_loci: list[int]


def analyze_landscape_exact(L: int, values: list[Fraction]) -> EpistasisReport:
    """Compute exact Walsh spectrum, Dirichlet energy, WT bias penalty, and local maxima."""
    if L < 1 or len(values) != (1 << L):
        raise ValueError("L must be >= 1 and values must have length 2^L")
    n = 1 << L
    coeffs = walsh_transform_exact(L, values)
    l2_sq = sum(v**2 for v in values) / n
    total_var = sum(coeffs[s] ** 2 for s in range(1, n))
    add_var = sum(coeffs[1 << i] ** 2 for i in range(L))
    epi_var = sum(coeffs[s] ** 2 for s in range(n) if _popcount(s) >= 2)

    locus_inf: list[Fraction] = []
    for i in range(L):
        bit = 1 << i
        inf_i = sum((values[x ^ bit] - values[x]) ** 2 for x in range(n)) / (4 * n)
        locus_inf.append(inf_i)
    dirichlet = sum(locus_inf, Fraction(0))

    wt_preds = wt_additive_predictor(L, values)
    wt_mse = sum((values[x] - wt_preds[x]) ** 2 for x in range(n)) / n
    c0_bias = sum((_popcount(s) - 1) * coeffs[s] for s in range(n) if _popcount(s) >= 2) ** 2
    ci_bias = sum(
        sum(coeffs[s] for s in range(n) if _popcount(s) >= 2 and ((s >> i) & 1)) ** 2
        for i in range(L)
    )
    wt_bias = c0_bias + ci_bias

    maxima: list[int] = []
    for x in range(n):
        if all(values[x ^ (1 << i)] < values[x] for i in range(L)):
            maxima.append(x)

    se_loci: list[int] = []
    for i in range(L):
        bit = 1 << i
        effects = [values[x ^ bit] - values[x] for x in range(n) if not ((x >> i) & 1)]
        if any(e > 0 for e in effects) and any(e < 0 for e in effects):
            se_loci.append(i)

    return EpistasisReport(
        l2_norm_sq=l2_sq,
        total_var=total_var,
        additive_var=add_var,
        epistatic_var=epi_var,
        dirichlet_energy=dirichlet,
        wt_mse=wt_mse,
        wt_bias_penalty=wt_bias,
        locus_influences=locus_inf,
        strict_local_maxima=maxima,
        sign_epistatic_loci=se_loci,
    )


def has_neutral_edge(L: int, values: list[Fraction]) -> bool:
    """True if two genotypes at Hamming distance 1 have equal fitness."""
    if L < 1 or len(values) != (1 << L):
        raise ValueError("L must be >= 1 and values must have length 2^L")
    return any(values[x] == values[x ^ (1 << i)] for x in range(1 << L) for i in range(L))


def reciprocal_sign_epistatic_squares(L: int, values: list[Fraction]) -> list[tuple[int, int, int]]:
    """All ``(i, j, z)`` with ``i < j``, ``z`` having bits ``i, j`` clear, and strictly reciprocal
    sign epistasis: both ``Delta_i`` and ``Delta_j`` strictly change sign across the square.

    Matches ``hasReciprocalSignEpistasisAt`` in ``Formal.Biophysics.EpistasisPoelwijk`` (the Lean
    definition allows any ``z``; a square is determined by its two clear-bit corner, so the
    restriction here only removes duplicates).
    """
    if L < 1 or len(values) != (1 << L):
        raise ValueError("L must be >= 1 and values must have length 2^L")
    found: list[tuple[int, int, int]] = []
    for i in range(L):
        for j in range(i + 1, L):
            bi, bj = 1 << i, 1 << j
            for z in range(1 << L):
                if z & bi or z & bj:
                    continue
                di0 = values[z | bi] - values[z]
                di1 = values[z | bi | bj] - values[z | bj]
                dj0 = values[z | bj] - values[z]
                dj1 = values[z | bi | bj] - values[z | bi]
                if di0 * di1 < 0 and dj0 * dj1 < 0:
                    found.append((i, j, z))
    return found
