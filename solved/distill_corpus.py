"""knowledge-distillation risk decomposition, corpus floors, and retrieval fusion."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def cross_entropy_kl_decomp(
    p: Sequence[float], q_teacher: Sequence[float], q_student: Sequence[float]
) -> dict[str, float]:
    """Cross-entropy and KL decomposition H(p, q_S) = H(p) + D_KL(p || q_S)."""
    if not p or len(p) != len(q_teacher) or len(p) != len(q_student):
        raise ValueError("p, q_teacher, and q_student must be non-empty of equal length")
    if (
        any(x <= 0.0 for x in p)
        or any(x <= 0.0 for x in q_teacher)
        or any(x <= 0.0 for x in q_student)
    ):
        raise ValueError("all probabilities must be strictly positive")
    h_p = -sum(pi * math.log(pi) for pi in p)
    h_t = -sum(pi * math.log(qt) for pi, qt in zip(p, q_teacher, strict=True))
    h_s = -sum(pi * math.log(qs) for pi, qs in zip(p, q_student, strict=True))
    kl_t = sum(pi * math.log(pi / qt) for pi, qt in zip(p, q_teacher, strict=True))
    kl_s = sum(pi * math.log(pi / qs) for pi, qs in zip(p, q_student, strict=True))
    return {"H_p": h_p, "H_teacher": h_t, "H_student": h_s, "KL_teacher": kl_t, "KL_student": kl_s}


def finite_corpus_total_risk(
    p_seen: Fraction, r_in: Fraction, r_ood: Fraction
) -> tuple[Fraction, Fraction]:
    """Return exact (total_risk, coverage_floor = (1 - p_seen) * r_ood)."""
    if p_seen < 0 or p_seen > 1 or r_in < 0 or r_ood < r_in:
        raise ValueError("must satisfy p_seen in [0, 1] and 0 <= r_in <= r_ood")
    total = p_seen * r_in + (1 - p_seen) * r_ood
    floor = (1 - p_seen) * r_ood
    return total, floor


def retrieval_optimal_blend(
    sigma0: Fraction, sigma_r: Fraction, rho: Fraction
) -> tuple[Fraction, Fraction]:
    """Return rational (optimal_weight w*, optimal_mse) for blending standalone and retrieved predictors."""
    if sigma0 <= 0 or sigma_r <= 0 or rho <= -1 or rho >= 1:
        raise ValueError("must satisfy sigma0, sigma_r > 0 and rho in (-1, 1)")
    denom = sigma0 * sigma0 + sigma_r * sigma_r - 2 * rho * sigma0 * sigma_r
    w_star = (sigma0 * sigma0 - rho * sigma0 * sigma_r) / denom
    mse_star = (sigma0 * sigma0 * sigma_r * sigma_r * (1 - rho * rho)) / denom
    return w_star, mse_star


def temperature_scaled_gap(z1: Fraction, z2: Fraction, temp: Fraction) -> Fraction:
    """Pairwise scaled logit gap |z1 / T - z2 / T|."""
    if temp <= 0:
        raise ValueError("temperature must be strictly positive")
    return abs(z1 - z2) / temp


def softmax(logits: Sequence[float], temperature: float) -> list[float]:
    """Softmax of logits / temperature (numerically stabilised)."""
    if not logits or temperature <= 0.0:
        raise ValueError("logits must be non-empty and temperature strictly positive")
    scaled = [z / temperature for z in logits]
    top = max(scaled)
    exps = [math.exp(v - top) for v in scaled]
    total = sum(exps)
    return [e / total for e in exps]


def min_separation(points: Sequence[Fraction]) -> Fraction:
    """Smallest pairwise distance of at least two points on the real line."""
    if len(points) < 2:
        raise ValueError("need at least two points")
    ordered = sorted(points)
    return min(b - a for a, b in zip(ordered, ordered[1:], strict=False))


def pigeonhole_error_floor(points: Sequence[Fraction], codebook_size: int) -> Fraction:
    """Lower bound delta / 2 on the worst-case reconstruction error of any quantiser with
    `codebook_size` < len(points) codewords, delta = minimum separation of the points.
    Pigeonhole + triangle inequality; not a Shannon rate-distortion bound."""
    if codebook_size < 1 or codebook_size >= len(points):
        raise ValueError("require 1 <= codebook_size < len(points)")
    return min_separation(points) / 2
