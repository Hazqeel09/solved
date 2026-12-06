"""Exact certificates and evaluators for discrete-time Thermodynamic Uncertainty Relations.

Matches the Lean 4 formalization in ``Formal.Physics.DiscreteTUR``:
- Discrete-time violation of the continuous-time form (V_J / mu_J^2) * Sigma >= 2 (known: Proesmans-Van den Broeck)
- Vincze-Le Cam triangular-discrimination discrete TUR and a maximizing hyperbolic-tangent current
- Discrete linear second-moment TUR mu_J^2 <= (Sigma / 2) * (V_J + mu_J^2)
- Fluctuation-theorem TUR (Timpanaro-Guarnieri-Goold-Landi) and Hasegawa-Van Vu bound
- Multi-current Bessel precision-sum bound and the 1/(k-1) ceiling for mu_sym-orthogonal currents
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class DiscreteTURSummary:
    """Exact and floating-point discrete-time TUR quantities for an antisymmetric current."""

    mean_j: Fraction
    second_moment: Fraction
    var_j: Fraction
    half_triangular: Fraction
    entropy_prod: float
    continuous_tur_product: float
    snr_sq: Fraction | None


def eval_discrete_tur_exact(
    probs: list[Fraction],
    involution: list[int],
    current: list[Fraction],
) -> DiscreteTURSummary:
    """Evaluate exact rational moments, half triangular discrimination, and entropy production."""
    n = len(probs)
    if n == 0 or len(involution) != n or len(current) != n:
        raise ValueError("probs, involution, and current must be nonempty and equal length")
    if sum(probs) != 1 or any(p <= 0 for p in probs):
        raise ValueError("probs must be strictly positive and sum to 1")
    for i in range(n):
        j = involution[i]
        if not (0 <= j < n) or involution[j] != i:
            raise ValueError("involution must satisfy tau(tau(i)) = i")
        if current[j] != -current[i]:
            raise ValueError("current must be antisymmetric: J(tau(i)) = -J(i)")

    mean_j = sum(p * j for p, j in zip(probs, current, strict=True))
    m2 = sum(p * (j**2) for p, j in zip(probs, current, strict=True))
    var_j = m2 - mean_j**2
    half_tri = sum(
        (probs[i] - probs[involution[i]]) ** 2 / (2 * (probs[i] + probs[involution[i]]))
        for i in range(n)
    )
    sigma = sum(
        float(probs[i]) * math.log(float(probs[i] / probs[involution[i]])) for i in range(n)
    )
    snr_sq = (mean_j**2) / var_j if var_j > 0 else None
    cont_prod = (float(var_j) / float(mean_j**2)) * sigma if mean_j != 0 else math.inf
    return DiscreteTURSummary(
        mean_j=mean_j,
        second_moment=m2,
        var_j=var_j,
        half_triangular=half_tri,
        entropy_prod=sigma,
        continuous_tur_product=cont_prod,
        snr_sq=snr_sq,
    )


def optimal_tanh_current(probs: list[Fraction], involution: list[int]) -> list[Fraction]:
    """Return the exact SNR-maximizing current J*(w) = (P(w) - P(tau w)) / (P(w) + P(tau w))."""
    n = len(probs)
    if n == 0 or len(involution) != n:
        raise ValueError("probs and involution must be nonempty and equal length")
    return [(probs[i] - probs[involution[i]]) / (probs[i] + probs[involution[i]]) for i in range(n)]


def solve_tight_tur_u0(sigma: float, tol: float = 1e-13) -> float:
    """Solve 2 u tanh(u) = sigma for u >= 0 by monotone bisection."""
    if sigma < 0.0:
        raise ValueError("sigma must be nonnegative")
    if sigma == 0.0:
        return 0.0
    lo, hi = 0.0, sigma + 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if 2.0 * mid * math.tanh(mid) < sigma:
            lo = mid
        else:
            hi = mid
        if hi - lo <= tol:
            break
    return 0.5 * (lo + hi)


def multi_channel_orthogonal_cert(
    k: int,
    p: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    """Construct k disjoint symmetric channels (2k trajectories) with forward bias p in (1/2, 1).

    Returns exact rationals:
    - per-channel SNR^2 = mu_J^2 / V_J
    - sum_a mu_{J_a}^2 / (V_{J_a} + mu_{J_a}^2)
    - half triangular discrimination (1/2) Delta(P, P_tilde)
    """
    if k < 1:
        raise ValueError("k must be >= 1")
    if not (Fraction(1, 2) < p < 1):
        raise ValueError("p must satisfy 1/2 < p < 1")
    probs: list[Fraction] = []
    inv: list[int] = []
    for c in range(k):
        probs.append(p / k)
        probs.append((1 - p) / k)
        inv.extend([2 * c + 1, 2 * c])
    snr_sum = Fraction(0)
    per_chan_snr = Fraction(0)
    half_tri = Fraction(0)
    for c in range(k):
        curr = [Fraction(0)] * (2 * k)
        curr[2 * c] = Fraction(1)
        curr[2 * c + 1] = Fraction(-1)
        res = eval_discrete_tur_exact(probs, inv, curr)
        assert res.snr_sq is not None
        per_chan_snr = res.snr_sq
        snr_sum += (res.mean_j**2) / res.second_moment
        half_tri = res.half_triangular
    return per_chan_snr, snr_sum, half_tri
