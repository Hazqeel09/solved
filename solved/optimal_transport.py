"""Exact rational and numerical certificates for optimal transport and score blindness.

Covers Kantorovich weak duality and complementary slackness, Sinkhorn entropic
regularization bias sandwiches, Gibbs-kernel KL optimality, Wasserstein-TV metric
sandwiches, and exact non-asymptotic Gaussian-mixture score-matching blindness.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class KantorovichCertificate:
    """Exact rational primal-dual Kantorovich comparison."""

    primal_cost: Fraction
    dual_value: Fraction
    duality_gap: Fraction
    complementary_slackness_holds: bool


def _as_fraction(x: int | Fraction) -> Fraction:
    if isinstance(x, bool):
        raise TypeError("boolean is not a valid numeric value")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    raise TypeError(f"expected int or Fraction, got {type(x).__name__}")


def kantorovich_duality_certificate_exact(
    a: Sequence[int | Fraction],
    b: Sequence[int | Fraction],
    cost: Sequence[Sequence[int | Fraction]],
    coupling: Sequence[Sequence[int | Fraction]],
    u: Sequence[int | Fraction],
    v: Sequence[int | Fraction],
) -> KantorovichCertificate:
    """Verify primal coupling, dual feasibility `u_i + v_j <= C_{ij}`, and exact gap."""
    m, n = len(a), len(b)
    if m == 0 or n == 0:
        raise ValueError("marginals must be non-empty")
    if len(u) != m or len(v) != n:
        raise ValueError("dual potential dimensions must match marginals")
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    u_f = [_as_fraction(x) for x in u]
    v_f = [_as_fraction(x) for x in v]
    c_mat = [[_as_fraction(x) for x in row] for row in cost]
    pi = [[_as_fraction(x) for x in row] for row in coupling]
    if len(c_mat) != m or any(len(row) != n for row in c_mat):
        raise ValueError("cost matrix shape mismatch")
    if len(pi) != m or any(len(row) != n for row in pi):
        raise ValueError("coupling shape mismatch")
    if any(pi[i][j] < 0 for i in range(m) for j in range(n)):
        raise ValueError("coupling entries must be non-negative")
    for i in range(m):
        if sum((pi[i][j] for j in range(n)), Fraction(0)) != a_f[i]:
            raise ValueError(f"row marginal mismatch at row {i}")
    for j in range(n):
        if sum((pi[i][j] for i in range(m)), Fraction(0)) != b_f[j]:
            raise ValueError(f"column marginal mismatch at col {j}")
    for i in range(m):
        for j in range(n):
            if u_f[i] + v_f[j] > c_mat[i][j]:
                raise ValueError(f"dual infeasibility at ({i}, {j})")
    primal = sum((pi[i][j] * c_mat[i][j] for i in range(m) for j in range(n)), Fraction(0))
    dual = sum((a_f[i] * u_f[i] for i in range(m)), Fraction(0)) + sum(
        (b_f[j] * v_f[j] for j in range(n)), Fraction(0)
    )
    cs_ok = all(u_f[i] + v_f[j] == c_mat[i][j] for i in range(m) for j in range(n) if pi[i][j] > 0)
    return KantorovichCertificate(
        primal_cost=primal,
        dual_value=dual,
        duality_gap=primal - dual,
        complementary_slackness_holds=cs_ok,
    )


def sinkhorn_entropic_sandwich_numeric(
    a: Sequence[float],
    b: Sequence[float],
    cost: Sequence[Sequence[float]],
    coupling: Sequence[Sequence[float]],
    eps: float,
) -> tuple[float, float, float, float]:
    """Return `(raw_cost, entropic_cost, upper_sandwich, mutual_info)`."""
    if eps < 0.0:
        raise ValueError("eps must be non-negative")
    m, n = len(a), len(b)
    if m == 0 or n == 0 or any(x <= 0.0 for x in a) or any(y <= 0.0 for y in b):
        raise ValueError("marginals must be strictly positive")
    h_a = -sum(x * math.log(x) for x in a)
    h_b = -sum(y * math.log(y) for y in b)
    raw = sum(coupling[i][j] * cost[i][j] for i in range(m) for j in range(n))
    mi = 0.0
    for i in range(m):
        for j in range(n):
            pij = coupling[i][j]
            if pij < 0.0:
                raise ValueError("coupling entries must be non-negative")
            if pij > 0.0:
                mi += pij * math.log(pij / (a[i] * b[j]))
    entropic = raw + eps * mi
    upper = raw + eps * min(h_a, h_b)
    return raw, entropic, upper, mi


def total_variation_exact(a: Sequence[int | Fraction], b: Sequence[int | Fraction]) -> Fraction:
    """Return exact rational total variation distance `(1/2) sum_i |a_i - b_i|`."""
    if not a or len(a) != len(b):
        raise ValueError("distributions must be non-empty and have equal length")
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    if any(x < 0 for x in a_f) or any(y < 0 for y in b_f):
        raise ValueError("probabilities must be non-negative")
    if sum(a_f, Fraction(0)) != 1 or sum(b_f, Fraction(0)) != 1:
        raise ValueError("distributions must sum to 1")
    return sum((abs(x - y) for x, y in zip(a_f, b_f)), Fraction(0)) / 2


def maximal_overlap_coupling_exact(
    a: Sequence[int | Fraction], b: Sequence[int | Fraction]
) -> list[list[Fraction]]:
    """Construct exact rational maximal-overlap coupling achieving `W_1 <= D_max * TV`."""
    tv = total_variation_exact(a, b)
    a_f = [_as_fraction(x) for x in a]
    b_f = [_as_fraction(x) for x in b]
    n = len(a_f)
    if tv == 0:
        return [[a_f[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    pos = [max(Fraction(0), a_f[i] - b_f[i]) for i in range(n)]
    neg = [max(Fraction(0), b_f[j] - a_f[j]) for j in range(n)]
    return [
        [
            (min(a_f[i], b_f[i]) if i == j else Fraction(0)) + (pos[i] * neg[j]) / tv
            for j in range(n)
        ]
        for i in range(n)
    ]


def score_mode_blindness_bound(
    w: float, w_prime: float, mu: float, x: float
) -> tuple[float, float, float]:
    """Return `(exact_fisher_integrand, pointwise_upper_envelope, integrated_fisher_ceiling)`
    for two 1D unit-variance Gaussian mixtures `w N(-mu, 1) + (1 - w) N(+mu, 1)`."""
    if not (0.0 < w < 1.0 and 0.0 < w_prime < 1.0):
        raise ValueError("mixture weights must lie in (0, 1)")
    phi = math.exp(-(x * x) / 2.0) / math.sqrt(2.0 * math.pi)
    a_val = (1.0 - w) * math.exp(mu * x) + w * math.exp(-mu * x)
    a_prime = (1.0 - w_prime) * math.exp(mu * x) + w_prime * math.exp(-mu * x)
    p_w = phi * math.exp(-(mu * mu) / 2.0) * a_val
    score_diff = 2.0 * mu * (w_prime - w) / (a_val * a_prime)
    integrand = p_w * score_diff * score_diff
    prefactor = (mu * mu * (w_prime - w) ** 2) / (
        2.0 * math.sqrt(w * (1.0 - w)) * (w_prime * (1.0 - w_prime))
    )
    integrated_ceiling = prefactor * math.exp(-(mu * mu) / 2.0)
    return integrand, integrated_ceiling * phi, integrated_ceiling
