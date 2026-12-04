"""Exact rational and numerical oracles for federated Top-k compression and client drift."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence


def topk_tail_ratio(vec: Sequence[Fraction], k: int) -> tuple[Fraction, Fraction]:
    """Return (discarded_sq_norm, theoretical_ceiling = (1 - k/d) * total_sq_norm)."""
    d = len(vec)
    if d == 0 or not (0 <= k <= d):
        raise ValueError("nonempty vec and 0 <= k <= len(vec) required")
    sqs = sorted((x * x for x in vec), reverse=True)
    total = sum(sqs, Fraction(0, 1))
    discarded = sum(sqs[k:], Fraction(0, 1))
    ceiling = (Fraction(1, 1) - Fraction(k, d)) * total
    return discarded, ceiling


def client_drift_decomposition(
    grads: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (sum ||g_i||^2, M ||g_bar||^2, sum ||g_i - g_bar||^2)."""
    if not grads or not grads[0]:
        raise ValueError("nonempty list of nonempty gradient vectors required")
    dim = len(grads[0])
    if any(len(g) != dim for g in grads):
        raise ValueError("all gradient vectors must have equal dimension")
    m = Fraction(len(grads), 1)
    g_bar = [sum(g[j] for g in grads) / m for j in range(dim)]
    total = sum(sum(v * v for v in g) for g in grads)
    mean_part = m * sum(v * v for v in g_bar)
    drift_part = sum(sum((g[j] - g_bar[j]) ** 2 for j in range(dim)) for g in grads)
    return total, mean_part, drift_part


def error_feedback_ball_radius(delta: Fraction, grad_bound: Fraction) -> Fraction:
    """Return invariant error-feedback residual radius ((1 - delta) / delta) * G."""
    if not (0 < delta <= 1) or grad_bound < 0:
        raise ValueError("require 0 < delta <= 1 and grad_bound >= 0")
    return ((Fraction(1, 1) - delta) / delta) * grad_bound


def optimal_local_steps(t_comm: float, drift_c: float) -> tuple[float, float]:
    """Return (H_star = sqrt(t_comm / c), min_cost = 2 * sqrt(c * t_comm))."""
    if t_comm <= 0.0 or drift_c <= 0.0:
        raise ValueError("t_comm and drift_c must be positive")
    return math.sqrt(t_comm / drift_c), 2.0 * math.sqrt(drift_c * t_comm)
