"""Exact-rational oracles for Top-k compression, error feedback, drift and client averaging."""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Sequence
from fractions import Fraction

from mpmath import iv

Vec = tuple[Fraction, ...]


def sqnorm(v: Sequence[Fraction]) -> Fraction:
    """Return the squared Euclidean norm of ``v``."""
    return sum((x * x for x in v), Fraction(0))


def topk_compress(vec: Sequence[Fraction], k: int) -> Vec:
    """Keep the ``k`` largest-magnitude coordinates (ties broken by lower index), zero the rest."""
    d = len(vec)
    if d == 0 or not (0 <= k <= d):
        raise ValueError("nonempty vec and 0 <= k <= len(vec) required")
    order = sorted(range(d), key=lambda i: (-abs(vec[i]), i))
    keep = set(order[:k])
    return tuple(x if i in keep else Fraction(0) for i, x in enumerate(vec))


def topk_tail_ratio(vec: Sequence[Fraction], k: int) -> tuple[Fraction, Fraction]:
    """Return ``(||v - topk(v)||^2, (1 - k/d) ||v||^2)``, computed from the actual compression."""
    d = len(vec)
    comp = topk_compress(vec, k)
    discarded = sqnorm([a - b for a, b in zip(vec, comp, strict=True)])
    ceiling = (Fraction(1) - Fraction(k, d)) * sqnorm(vec)
    return discarded, ceiling


def min_discarded_energy_bruteforce(vec: Sequence[Fraction], k: int) -> Fraction:
    """Minimum over all ``k``-subsets of the squared norm of the discarded coordinates."""
    d = len(vec)
    if d == 0 or not (0 <= k <= d):
        raise ValueError("nonempty vec and 0 <= k <= len(vec) required")
    total = sqnorm(vec)
    return min(
        total - sum((vec[i] ** 2 for i in S), Fraction(0))
        for S in itertools.combinations(range(d), k)
    )


def client_drift_decomposition(
    grads: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return ``(sum ||g_i||^2, M ||g_bar||^2, sum ||g_i - g_bar||^2)``."""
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


def randk_outcomes(vec: Sequence[Fraction], k: int) -> list[tuple[Fraction, Vec]]:
    """Exact law of the unbiased rand-k compressor: uniform ``k``-subset ``S``, output ``(d/k) v_S``.

    Returns ``[(probability, output_vector), ...]``; it is an ``omega``-compressor with
    ``omega = d/k - 1`` (variance ``omega ||v||^2``).
    """
    d = len(vec)
    if d == 0 or not (1 <= k <= d):
        raise ValueError("nonempty vec and 1 <= k <= len(vec) required")
    subsets = list(itertools.combinations(range(d), k))
    p = Fraction(1, len(subsets))
    scale = Fraction(d, k)
    return [
        (p, tuple(scale * x if i in S else Fraction(0) for i, x in enumerate(vec))) for S in subsets
    ]


def averaged_compression_error(
    client_vecs: Sequence[Sequence[Fraction]], k: int
) -> tuple[Fraction, Fraction]:
    """Exact ``E||(1/M) sum_i Y_i - (1/M) sum_i v_i||^2`` for independent rand-k compressors.

    Enumerates the full product space of the ``M`` independent compressor outputs.  Returns
    ``(expected_squared_error, (1/M^2) sum_i E||Y_i - v_i||^2)`` (equal when independent).
    """
    if not client_vecs:
        raise ValueError("need at least one client")
    laws = [randk_outcomes(v, k) for v in client_vecs]
    m = len(client_vecs)
    dim = len(client_vecs[0])
    mean = [sum(v[j] for v in client_vecs) / m for j in range(dim)]
    total = Fraction(0)
    for combo in itertools.product(*laws):
        prob = Fraction(1)
        avg = [Fraction(0)] * dim
        for p, y in combo:
            prob *= p
            avg = [a + b for a, b in zip(avg, y, strict=True)]
        total += prob * sqnorm([a / m - mu for a, mu in zip(avg, mean, strict=True)])
    per_client = sum(
        (sum((p * sqnorm([a - b for a, b in zip(y, v, strict=True)]) for p, y in law), Fraction(0)))
        for law, v in zip(laws, client_vecs, strict=True)
    )
    return total, per_client / (m * m)


def error_feedback_run(
    grads: Sequence[Sequence[Fraction]],
    compress: Callable[[Sequence[Fraction]], Sequence[Fraction]],
) -> list[Vec]:
    """Run the EF residual recursion ``e_{t+1} = (e_t + g_t) - C(e_t + g_t)`` from ``e_0 = 0``.

    Returns ``[e_0, ..., e_T]``.
    """
    if not grads:
        raise ValueError("need at least one gradient")
    e: Vec = tuple(Fraction(0) for _ in grads[0])
    out = [e]
    for g in grads:
        p = tuple(a + b for a, b in zip(e, g, strict=True))
        c = compress(p)
        e = tuple(a - b for a, b in zip(p, c, strict=True))
        out.append(e)
    return out


def error_feedback_radius_interval(delta: Fraction, grad_bound: Fraction):
    """Return an ``mpmath.iv`` enclosure of ``rho G / (1 - rho)``, ``rho = sqrt(1 - delta)``."""
    if not (0 < delta <= 1) or grad_bound < 0:
        raise ValueError("require 0 < delta <= 1 and grad_bound >= 0")
    rho = iv.sqrt(iv.mpf(1) - iv.mpf(delta.numerator) / delta.denominator)
    return rho * (iv.mpf(grad_bound.numerator) / grad_bound.denominator) / (1 - rho)


def optimal_local_steps(t_comm: float, drift_c: float) -> tuple[float, float]:
    """Return ``(H_star = sqrt(t_comm / c), 2 sqrt(c t_comm))`` (float sanity values)."""
    if t_comm <= 0.0 or drift_c <= 0.0:
        raise ValueError("t_comm and drift_c must be positive")
    return math.sqrt(t_comm / drift_c), 2.0 * math.sqrt(drift_c * t_comm)
