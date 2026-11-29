"""Exact and numerical certificates for conformational pre-organization and CS/IF kinetics.

Implements the exact thermodynamic reorganization decomposition, subspace
rigidification gain-and-penalty law, global Conformational-Selection slow
relaxation tricotomy (including kinetic reversal), and 4-state CS/IF flux
crossover corresponding to ``results/preorganization-binding-barriers`` and
``formal/Formal/Biophysics/Preorganization.lean``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

Number = Fraction | int


def _to_frac(value: Number) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


def boltzmann_dist(energies: Sequence[float], beta: float) -> list[float]:
    """Boltzmann distribution ``P(x) = exp(-beta E_x) / Z``."""
    if not energies:
        raise ValueError("energies must be non-empty")
    if beta <= 0.0:
        raise ValueError("beta must be > 0")
    shifts = [-beta * e for e in energies]
    m = max(shifts)
    unnorm = [math.exp(s - m) for s in shifts]
    z = sum(unnorm)
    return [v / z for v in unnorm]


def free_energy(energies: Sequence[float], beta: float) -> float:
    """Helmholtz free energy ``F = -(1 / beta) ln sum_x exp(-beta E_x)``."""
    if not energies:
        raise ValueError("energies must be non-empty")
    if beta <= 0.0:
        raise ValueError("beta must be > 0")
    shifts = [-beta * e for e in energies]
    m = max(shifts)
    log_z = m + math.log(sum(math.exp(s - m) for s in shifts))
    return -log_z / beta


def shannon_entropy(p: Sequence[float]) -> float:
    """Shannon entropy ``H(p) = -sum_x p_x ln p_x`` in nats."""
    return -sum(px * math.log(px) for px in p if px > 0.0)


@dataclass(frozen=True)
class ReorganizationAudit:
    """Exact binding free-energy reorganization and strain--entropy decomposition."""

    delta_f_bind: float
    mean_interaction_bound: float
    delta_f_reorg: float
    strain_enthalpy: float
    entropy_penalty: float
    kl_p1_p0: float


def reorganization_audit(
    e0: Sequence[float],
    v_int: Sequence[float],
    beta: float = 1.0,
) -> ReorganizationAudit:
    """Decompose ``Delta F_bind = E_{P1}[V] + beta^(-1) KL(P1 || P0) = E_{P1}[V] + Delta H_strain - T Delta S_conf``."""
    if not e0 or len(e0) != len(v_int):
        raise ValueError("e0 and v_int must be non-empty of equal length")
    e1 = [a + b for a, b in zip(e0, v_int, strict=True)]
    p0 = boltzmann_dist(e0, beta)
    p1 = boltzmann_dist(e1, beta)
    df_bind = free_energy(e1, beta) - free_energy(e0, beta)
    mean_v = sum(px * vx for px, vx in zip(p1, v_int, strict=True))
    kl = sum(q * math.log(q / p) for p, q in zip(p0, p1, strict=True) if q > 0.0)
    reorg = kl / beta
    strain = sum((q - p) * e for p, q, e in zip(p0, p1, e0, strict=True))
    ent_pen = (shannon_entropy(p0) - shannon_entropy(p1)) / beta
    return ReorganizationAudit(
        delta_f_bind=df_bind,
        mean_interaction_bound=mean_v,
        delta_f_reorg=reorg,
        strain_enthalpy=strain,
        entropy_penalty=ent_pen,
        kl_p1_p0=kl,
    )


def rigidification_shift(
    e0: Sequence[float],
    v_int: Sequence[float],
    subset_indices: Sequence[int],
    beta: float = 1.0,
) -> tuple[float, float, float]:
    """Return ``(Delta Delta F_preorg, p_A, q_A)`` for rigidifying to ``subset_indices``."""
    if not subset_indices:
        raise ValueError("subset_indices must be non-empty")
    e1 = [a + b for a, b in zip(e0, v_int, strict=True)]
    p0 = boltzmann_dist(e0, beta)
    p1 = boltzmann_dist(e1, beta)
    idx_set = sorted(set(subset_indices))
    p_a = sum(p0[i] for i in idx_set)
    q_a = sum(p1[i] for i in idx_set)
    df_full = free_energy(e1, beta) - free_energy(e0, beta)
    df_sub = free_energy([e1[i] for i in idx_set], beta) - free_energy(
        [e0[i] for i in idx_set], beta
    )
    return df_sub - df_full, p_a, q_a


def cs_slow_rate(k1: float, km1: float, kon: float, koff: float, c: float) -> float:
    """Exact slow relaxation eigenvalue ``k_obs(c)`` of 3-state Conformational Selection."""
    if k1 <= 0.0 or km1 <= 0.0 or kon <= 0.0 or koff <= 0.0 or c < 0.0:
        raise ValueError("rates must be > 0 and concentration c >= 0")
    sigma = k1 + km1 + kon * c + koff
    delta = k1 * kon * c + (k1 + km1) * koff
    disc = max(0.0, sigma * sigma - 4.0 * delta)
    return 0.5 * (sigma - math.sqrt(disc))


def cs_if_flux_ratio_exact(
    k1: Number,
    k2_star: Number,
    kon1: Number,
    kon2: Number,
    c: Number,
) -> Fraction:
    """Exact Hammes--Chang--Oas CS/IF pathway flux ratio ``J_CS(c) / J_IF(c)``."""
    k1f, k2f, o1f, o2f, cf = (
        _to_frac(k1),
        _to_frac(k2_star),
        _to_frac(kon1),
        _to_frac(kon2),
        _to_frac(c),
    )
    if k1f <= 0 or k2f <= 0 or o1f <= 0 or o2f <= 0 or cf <= 0:
        raise ValueError("all rates and concentration must be strictly positive")
    return (k1f * o2f * (k2f + o1f * cf)) / (k2f * o1f * (k1f + o2f * cf))


def cs_if_crossover_exact(
    k1: Number,
    k2_star: Number,
    kon1: Number,
    kon2: Number,
) -> Fraction:
    """Exact unique CS/IF crossover concentration ``c*`` where ``J_CS(c*) = J_IF(c*)``."""
    k1f, k2f, o1f, o2f = _to_frac(k1), _to_frac(k2_star), _to_frac(kon1), _to_frac(kon2)
    if k1f <= 0 or k2f <= 0 or o1f <= 0 or o2f <= 0:
        raise ValueError("all rates must be strictly positive")
    if (o2f - o1f) * (k2f - k1f) <= 0:
        raise ValueError(
            "no positive crossover: requires (kon2 - kon1) and (k2* - k1) to share strict sign"
        )
    return (k1f * k2f * (o2f - o1f)) / (o1f * o2f * (k2f - k1f))
