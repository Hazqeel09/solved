"""Oracles for the finite InfoNCE mutual-information bound and four elementary identities.

The InfoNCE loss is computed by brute-force enumeration of every candidate tuple (one positive
and ``K - 1`` independent negatives), with exact ``Fraction`` sampling probabilities and
``mpmath.iv`` interval arithmetic for the softmax logarithms.  This is independent of the
proof in ``formal/Formal/Stats/ContrastiveInfo.lean`` (which goes through a Gibbs inequality
and a change of reference measure).
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import product
from typing import Sequence

from mpmath import iv


def _to_iv(x):
    if isinstance(x, Fraction):
        return iv.mpf(x.numerator) / iv.mpf(x.denominator)
    return iv.mpf(x)


def check_joint(joint: Sequence[Sequence[Fraction]]) -> tuple[list[Fraction], list[Fraction]]:
    """Validate a joint law with strictly positive marginals; return ``(P_X, P_Y)`` (exact)."""
    if not joint or not joint[0] or any(len(r) != len(joint[0]) for r in joint):
        raise ValueError("joint must be a nonempty rectangular array")
    if any(v < 0 for r in joint for v in r) or sum(sum(r) for r in joint) != 1:
        raise ValueError("joint must be nonnegative and sum to exactly 1")
    px = [sum(r) for r in joint]
    py = [sum(joint[x][y] for x in range(len(joint))) for y in range(len(joint[0]))]
    if any(v <= 0 for v in px) or any(v <= 0 for v in py):
        raise ValueError("marginals must be strictly positive (drop zero-probability outcomes)")
    return px, py


def mutual_information(joint: Sequence[Sequence[Fraction]]):
    """``I(X;Y)`` in nats as an interval."""
    px, py = check_joint(joint)
    acc = iv.mpf(0)
    for x, row in enumerate(joint):
        for y, v in enumerate(row):
            if v != 0:
                acc += _to_iv(v) * iv.log(_to_iv(v / (px[x] * py[y])))
    return acc


def optimal_critic(joint: Sequence[Sequence[Fraction]]):
    """The density-ratio critic ``log P(x,y)/(P_X P_Y)`` (``-inf`` entries are replaced by ``-60``)."""
    px, py = check_joint(joint)
    return [
        [iv.log(_to_iv(v / (px[x] * py[y]))) if v != 0 else iv.mpf(-60) for y, v in enumerate(row)]
        for x, row in enumerate(joint)
    ]


def slot_probability(
    joint: Sequence[Sequence[Fraction]], k: int, x: int, ys: Sequence[int]
) -> Fraction:
    """Probability that ``x`` is drawn, its positive ``ys[k] ~ P(.|x)`` sits in slot ``k`` and the
    other slots hold independent draws from ``P_Y`` (exact)."""
    _, py = check_joint(joint)
    q = joint[x][ys[k]]
    for j, y in enumerate(ys):
        if j != k:
            q *= py[y]
    return q


def infonce_loss_exact(
    joint: Sequence[Sequence[Fraction]], critic: Sequence[Sequence], k_count: int
):
    """InfoNCE loss ``-(1/K) sum_k E[log softmax_k]`` by full enumeration (interval).

    ``critic[x][y]`` are real scores (Fractions, floats or intervals).
    """
    if k_count < 1:
        raise ValueError("k_count must be at least 1")
    check_joint(joint)
    nx, ny = len(joint), len(joint[0])
    if len(critic) != nx or any(len(r) != ny for r in critic):
        raise ValueError("critic shape must match the joint law")
    total = iv.mpf(0)
    for ys in product(range(ny), repeat=k_count):
        for x in range(nx):
            scores = [_to_iv(critic[x][y]) for y in ys]
            lse = iv.log(sum((iv.exp(s) for s in scores[1:]), iv.exp(scores[0])))
            for k in range(k_count):
                q = slot_probability(joint, k, x, ys)
                if q != 0:
                    total += _to_iv(q) * (scores[k] - lse)
    return -total / k_count


def infonce_loss(logits: Sequence[float], pos_idx: int) -> tuple[float, float]:
    """Per-sample softmax loss ``log sum_j exp(s_j - s_pos)`` and ``log K`` (float; elementary).

    The loss is nonnegative and equals ``log K`` at tied logits; it is not a mutual-information
    statement (see ``infonce_loss_exact`` and the Lean theorem ``infonce_lower_bound``).
    """
    k = len(logits)
    if k < 1 or not (0 <= pos_idx < k):
        raise ValueError("nonempty logits and valid pos_idx required")
    s0 = logits[pos_idx]
    return math.log(sum(math.exp(s - s0) for s in logits)), math.log(float(k))


def ewc_quadratic_minimizer(
    h2: Fraction, fisher_f: Fraction, th1: Fraction, th2: Fraction
) -> tuple[Fraction, Fraction]:
    """Exact minimizer and minimum of ``(h2/2)(t - th2)^2 + (F/2)(t - th1)^2``."""
    if h2 <= 0 or fisher_f <= 0:
        raise ValueError("h2 and fisher_f must be positive")
    th_star = (h2 * th2 + fisher_f * th1) / (h2 + fisher_f)
    j_min = Fraction(1, 2) * (h2 * fisher_f / (h2 + fisher_f)) * (th2 - th1) ** 2
    return th_star, j_min


def ewc_objective(h2: Fraction, fisher_f: Fraction, th1: Fraction, th2: Fraction, t: Fraction):
    """The quadratic objective itself (used as an independent oracle)."""
    return h2 / 2 * (t - th2) ** 2 + fisher_f / 2 * (t - th1) ** 2


def kv_cache_logit_drift_bound(query_norm: float, key_err: float, head_dim: int) -> float:
    """Float helper for the Cauchy-Schwarz drift ceiling ``||q|| eps / sqrt(d)``."""
    if query_norm < 0.0 or key_err < 0.0 or head_dim < 1:
        raise ValueError("nonnegative norms and head_dim >= 1 required")
    return query_norm * key_err / math.sqrt(float(head_dim))


def kv_drift_squares(
    q: Sequence[Fraction], k: Sequence[Fraction], k_hat: Sequence[Fraction], head_dim: int
) -> tuple[Fraction, Fraction]:
    """Exact squares of the scaled logit drift and of the bound ``||q|| ||k - k_hat|| / sqrt(d)``.

    Returns ``((q.(k - k_hat))^2 / d, ||q||^2 ||k - k_hat||^2 / d)``; the first never exceeds the
    second.
    """
    if not (len(q) == len(k) == len(k_hat)) or head_dim < 1:
        raise ValueError("equal-length vectors and head_dim >= 1 required")
    delta = [a - b for a, b in zip(k, k_hat)]
    dot = sum((a * b for a, b in zip(q, delta)), Fraction(0))
    nq = sum((a * a for a in q), Fraction(0))
    nd = sum((a * a for a in delta), Fraction(0))
    return dot * dot / head_dim, nq * nd / head_dim


def alignment_identity(
    u: Sequence[Fraction], v: Sequence[Fraction], tau: Fraction
) -> tuple[Fraction, Fraction]:
    """For unit vectors, return ``(-<u,v>/tau, (||u-v||^2 - 2)/(2 tau))`` (equal)."""
    if tau <= 0 or len(u) != len(v):
        raise ValueError("tau > 0 and equal-length vectors required")
    if sum((a * a for a in u), Fraction(0)) != 1 or sum((a * a for a in v), Fraction(0)) != 1:
        raise ValueError("u and v must be exact unit vectors")
    dot = sum((a * b for a, b in zip(u, v)), Fraction(0))
    dist2 = sum(((a - b) ** 2 for a, b in zip(u, v)), Fraction(0))
    return -dot / tau, (dist2 - 2) / (2 * tau)


def sink_mass_floor(weights: Sequence[Fraction], sink: int) -> Fraction:
    """Largest ``m`` with ``sum_{i != sink} a_i <= 1 - m``, namely ``a_sink`` (exact arithmetic)."""
    if not weights or not (0 <= sink < len(weights)):
        raise ValueError("nonempty weights and valid sink index required")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must be a probability vector")
    return 1 - sum((w for i, w in enumerate(weights) if i != sink), Fraction(0))
