"""Exact rational and floating-point oracles for assignment swaps and occlusion horizons."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def hungarian_two_track_costs(
    x1: Sequence[Fraction],
    x2: Sequence[Fraction],
    z1: Sequence[Fraction],
    z2: Sequence[Fraction],
) -> tuple[Fraction, Fraction]:
    """Return (true-assignment squared cost, swapped-assignment squared cost)."""
    if not (len(x1) == len(x2) == len(z1) == len(z2) and len(x1) > 0):
        raise ValueError("all vectors must be non-empty and have matching dimension")
    c_true = sum(((a - b) ** 2 for a, b in zip(z1, x1, strict=True)), Fraction(0)) + sum(
        ((a - b) ** 2 for a, b in zip(z2, x2, strict=True)), Fraction(0)
    )
    c_swap = sum(((a - b) ** 2 for a, b in zip(z1, x2, strict=True)), Fraction(0)) + sum(
        ((a - b) ** 2 for a, b in zip(z2, x1, strict=True)), Fraction(0)
    )
    return c_true, c_swap


def gaussian_swap_chernoff_margin(delta_prob: float) -> float:
    """Minimum Mahalanobis separation sqrt(8 ln(1 / (2 delta))) at which the expression exp(-x^2/8)/2 is <= delta."""
    if not (0.0 < delta_prob <= 0.5):
        raise ValueError("delta_prob must lie in (0, 0.5]")
    return math.sqrt(8.0 * math.log(1.0 / (2.0 * delta_prob)))


def joint_spectral_mahalanobis(
    spatial_sep: float, sigma_pos: float, feature_sep: float, sigma_feat: float
) -> float:
    """Joint Mahalanobis distance sqrt((Delta / sigma)^2 + (Delta_f / sigma_f)^2)."""
    if sigma_pos <= 0.0 or sigma_feat <= 0.0 or spatial_sep < 0.0 or feature_sep < 0.0:
        raise ValueError("sigmas must be positive and separations nonnegative")
    return math.hypot(spatial_sep / sigma_pos, feature_sep / sigma_feat)


def max_safe_occlusion_steps(
    p0: Fraction, q_step: Fraction, r_cap: Fraction, kappa: Fraction
) -> tuple[Fraction, int]:
    """Return (exact real ceiling ((R_cap/kappa)^2 - P0)/Q, integer floor k_max)."""
    if p0 < 0 or q_step <= 0 or r_cap <= 0 or kappa <= 0:
        raise ValueError("require p0 >= 0, q_step > 0, r_cap > 0, kappa > 0")
    real_limit = ((r_cap / kappa) ** 2 - p0) / q_step
    k_max = math.floor(real_limit) if real_limit >= 0 else -1
    return real_limit, k_max


def should_continue_blind_occlusion(k_go: int, k_max: int) -> bool:
    """Certified feasibility decision rule: continue iff k_go <= k_max."""
    if k_go < 0:
        raise ValueError("k_go must be nonnegative")
    return k_go <= k_max


def assignment_cost(cost: Sequence[Sequence[Fraction]], perm: Sequence[int]) -> Fraction:
    """Total cost sum_i cost[i][perm[i]] of an assignment (perm must be a permutation)."""
    n = len(cost)
    if sorted(perm) != list(range(n)) or any(len(row) != n for row in cost):
        raise ValueError("cost must be square and perm a permutation of range(n)")
    return sum((cost[i][perm[i]] for i in range(n)), Fraction(0))


def hungarian(
    cost: Sequence[Sequence[Fraction]],
) -> tuple[Fraction, list[int], list[Fraction], list[Fraction]]:
    """Kuhn-Munkres with exact potentials; returns (min cost, assignment, u, v).

    The potentials satisfy u[i] + v[j] <= cost[i][j] and are tight on the assignment.
    """
    n = len(cost)
    if n == 0 or any(len(row) != n for row in cost):
        raise ValueError("cost must be a non-empty square matrix")
    inf = None
    u = [Fraction(0)] * (n + 1)
    v = [Fraction(0)] * (n + 1)
    match = [0] * (n + 1)
    way = [0] * (n + 1)
    for i in range(1, n + 1):
        match[0] = i
        j0 = 0
        minv: list[Fraction | None] = [inf] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = match[j0]
            delta: Fraction | None = inf
            j1 = 0
            for j in range(1, n + 1):
                if used[j]:
                    continue
                cur = cost[i0 - 1][j - 1] - u[i0] - v[j]
                m = minv[j]
                if m is None or cur < m:
                    minv[j] = cur
                    way[j] = j0
                m = minv[j]
                assert m is not None
                if delta is None or m < delta:
                    delta = m
                    j1 = j
            assert delta is not None
            for j in range(n + 1):
                if used[j]:
                    u[match[j]] += delta
                    v[j] -= delta
                else:
                    m = minv[j]
                    if m is not None:
                        minv[j] = m - delta
            j0 = j1
            if match[j0] == 0:
                break
        while True:
            j1 = way[j0]
            match[j0] = match[j1]
            j0 = j1
            if j0 == 0:
                break
    perm = [0] * n
    for j in range(1, n + 1):
        perm[match[j] - 1] = j - 1
    return assignment_cost(cost, perm), perm, u[1:], v[1:]


def occluded_variance(p0: Fraction, q_step: Fraction, steps: int) -> Fraction:
    """Predicted variance after `steps` measurement-free steps, by iterating P <- P + Q."""
    if p0 < 0 or q_step <= 0 or steps < 0:
        raise ValueError("require p0 >= 0, q_step > 0, steps >= 0")
    p = p0
    for _ in range(steps):
        p += q_step
    return p


def safe_horizon(p0: Fraction, q_step: Fraction, r_cap: Fraction, kappa: Fraction) -> int | None:
    """Largest K with kappa * sqrt(P0 + K Q) <= R_cap (exact floor); None if even K=0 is unsafe."""
    if p0 < 0 or q_step <= 0 or r_cap <= 0 or kappa <= 0:
        raise ValueError("require p0 >= 0, q_step > 0, r_cap > 0, kappa > 0")
    limit = ((r_cap / kappa) ** 2 - p0) / q_step
    return None if limit < 0 else math.floor(limit)


def blind_cost(
    p0: Fraction,
    q_step: Fraction,
    r_cap: Fraction,
    kappa: Fraction,
    step_energy: Fraction,
    penalty: Fraction,
    k_go: int,
) -> Fraction:
    """Blind-continuation cost: k_go * c plus the penalty iff the envelope exceeds R_cap."""
    p = occluded_variance(p0, q_step, k_go)
    violated = kappa * kappa * p > r_cap * r_cap
    return k_go * step_energy + (penalty if violated else Fraction(0))
