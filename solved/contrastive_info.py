"""Exact rational and numerical oracles for InfoNCE, EWC Pareto, and KV-cache logit drift."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def infonce_loss(logits: Sequence[float], pos_idx: int) -> tuple[float, float]:
    """Return (infonce_loss, log_k_cap) for candidate logits with positive index pos_idx."""
    k = len(logits)
    if k < 1 or not (0 <= pos_idx < k):
        raise ValueError("nonempty logits and valid pos_idx required")
    s0 = logits[pos_idx]
    loss = math.log(sum(math.exp(s - s0) for s in logits))
    return loss, math.log(float(k))


def ewc_pareto_optimum(
    h2: Fraction, fisher_f: Fraction, th1: Fraction, th2: Fraction
) -> tuple[Fraction, Fraction]:
    """Return exact EWC minimizer theta_star and irreducible loss J(theta_star)."""
    if h2 <= 0 or fisher_f <= 0:
        raise ValueError("h2 and fisher_f must be positive")
    th_star = (h2 * th2 + fisher_f * th1) / (h2 + fisher_f)
    j_min = Fraction(1, 2) * (h2 * fisher_f / (h2 + fisher_f)) * (th2 - th1) * (th2 - th1)
    return th_star, j_min


def kv_cache_logit_drift_bound(query_norm: float, key_err: float, head_dim: int) -> float:
    """Return exact scaled attention-logit drift ceiling ||q|| * eps / sqrt(d)."""
    if query_norm < 0.0 or key_err < 0.0 or head_dim < 1:
        raise ValueError("nonnegative norms and head_dim >= 1 required")
    return query_norm * key_err / math.sqrt(float(head_dim))
