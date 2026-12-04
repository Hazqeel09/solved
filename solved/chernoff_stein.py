"""Exact and numerical oracles for Neyman-Pearson, Chernoff-Bhattacharyya, and attribution length."""

from __future__ import annotations

import math
from typing import Sequence


def overlap_and_chernoff(
    p: Sequence[float], q: Sequence[float], t: float = 0.5
) -> tuple[float, float]:
    """Return (sum min(p_x, q_x), sum p_x^t q_x^(1-t)) for finite distributions p, q."""
    if not p or len(p) != len(q) or not (0.0 < t < 1.0):
        raise ValueError("nonempty equal-length distributions and t in (0, 1) required")
    if any(x < 0.0 for x in p) or any(y < 0.0 for y in q):
        raise ValueError("probabilities must be nonnegative")
    overlap = sum(min(px, qx) for px, qx in zip(p, q))
    chernoff = sum((px**t) * (qx ** (1.0 - t)) for px, qx in zip(p, q))
    return overlap, chernoff


def min_document_length(chernoff_exp: float, target_eps: float) -> float:
    """Return exact minimum document length ln(1 / eps) / C."""
    if chernoff_exp <= 0.0 or not (0.0 < target_eps < 1.0):
        raise ValueError("require chernoff_exp > 0 and target_eps in (0, 1)")
    return math.log(1.0 / target_eps) / chernoff_exp


def multiclass_union_bound(exponents: Sequence[float], doc_len: float) -> tuple[float, float]:
    """Return (exact_union_sum, min_exponent_ceiling) across rival classes."""
    if not exponents or doc_len < 0.0 or any(c <= 0.0 for c in exponents):
        raise ValueError("positive exponents and nonnegative doc_len required")
    exact_sum = sum(math.exp(-doc_len * c) for c in exponents)
    ceil = len(exponents) * math.exp(-doc_len * min(exponents))
    return exact_sum, ceil
