"""Sharp ranking envelopes implied by total variation overlap between two distributions.

Companion to ``results/separability-ceiling/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Stats/RankingEnvelopes.lean``.

Covers four ranking and early-enrichment metrics parameterized by total variation
distance ``delta = TV(P, Q) in [0, 1]`` and positive prevalence ``pi in (0, 1)``:
1. ROC-AUC (two-sided sharp envelope: ``(1 + delta)/2 <= AUC* <= 1/2 + delta - delta^2/2``).
2. PR-AUC / AUPRC (two-sided sharp envelope: ``pi/(1-(1-pi)delta) <= PR-AUC* <= Phi_max(pi, delta)``).
3. Top-``chi`` Enrichment Factor (sharp ceiling ``min(1/chi, 1/pi, 1 + (1-pi)delta/chi)``).
4. Population ``BEDROC(alpha)`` (sharp ceiling converging to ``1/2 + delta - delta^2/2`` as ``alpha -> 0+``).
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def _check_unit(
    value: float, name: str, *, strict_low: bool = False, strict_high: bool = False
) -> float:
    x = float(value)
    lo_ok = x > 0.0 if strict_low else x >= 0.0
    hi_ok = x < 1.0 if strict_high else x <= 1.0
    if not (lo_ok and hi_ok):
        bounds = f"{'(' if strict_low else '['}0, 1{')' if strict_high else ']'}"
        raise ValueError(f"{name} must lie in {bounds}, got {value}")
    return x


def tv_auc_ceiling(delta: float) -> float:
    """Sharp upper bound ``1/2 + delta - delta^2/2`` on ROC-AUC given ``TV(P, Q) = delta``."""
    d = _check_unit(delta, "delta")
    return 0.5 + d - d * d / 2.0


def tv_auc_ceiling_exact(delta: Fraction) -> Fraction:
    """Exact rational ROC-AUC ceiling ``1/2 + delta - delta^2/2``."""
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError(f"delta must lie in [0, 1], got {delta}")
    return Fraction(1, 2) + delta - delta * delta / 2


def tv_auc_lower(delta: float) -> float:
    """Sharp lower bound ``(1 + delta)/2`` on optimal (convex-ROC) AUC given ``TV(P, Q) = delta``."""
    return (1.0 + _check_unit(delta, "delta")) / 2.0


def naive_ceiling(delta: float) -> float:
    """Alias for ``(1 + delta)/2``: the Bayes *accuracy* ceiling and *lower* bound on optimal AUC."""
    return tv_auc_lower(delta)


def construction_auc(delta: float) -> float:
    """ROC-AUC of the 3-point extremal construction ``P=(0,1-d,d), Q=(d,1-d,0)``."""
    d = _check_unit(delta, "delta")
    # Exact decomposition: P(a)*Q(b) + P(a)*Q(u) + P(u)*Q(b) + 1/2 * P(u)*Q(u)
    return d * d + 2.0 * d * (1.0 - d) + 0.5 * (1.0 - d) ** 2


def pr_auc_lower(pi: float, delta: float) -> float:
    """Sharp lower bound ``pi / (1 - (1 - pi) * delta)`` on optimal PR-AUC given ``(pi, delta)``."""
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    return p / (1.0 - (1.0 - p) * d)


def pr_auc_lower_exact(pi: Fraction, delta: Fraction) -> Fraction:
    """Exact rational lower bound on optimal PR-AUC."""
    if not (Fraction(0) < pi < Fraction(1)):
        raise ValueError("pi must lie in (0, 1)")
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError("delta must lie in [0, 1]")
    return pi / (Fraction(1) - (Fraction(1) - pi) * delta)


def pr_auc_upper(pi: float, delta: float) -> float:
    """Sharp upper bound ``Phi_max(pi, delta)`` on PR-AUC over all scorers with ``TV <= delta``."""
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    if d == 0.0:
        return p
    if d == 1.0:
        return 1.0
    return d + p * (1.0 - d) + p * (1.0 - p) * d * math.log((1.0 - (1.0 - p) * d) / (p * d))


def enrichment_factor_ceiling(pi: float, delta: float, chi: float) -> float:
    """Sharp upper bound ``min(1/chi, 1/pi, 1 + (1-pi)*delta/chi)`` on Top-``chi`` EF."""
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    c = _check_unit(chi, "chi", strict_low=True, strict_high=False)
    return min(1.0 / c, 1.0 / p, 1.0 + (1.0 - p) * d / c)


def enrichment_factor_ceiling_exact(pi: Fraction, delta: Fraction, chi: Fraction) -> Fraction:
    """Exact rational Top-``chi`` Enrichment Factor ceiling."""
    if not (Fraction(0) < pi < Fraction(1)):
        raise ValueError("pi must lie in (0, 1)")
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError("delta must lie in [0, 1]")
    if not (Fraction(0) < chi <= Fraction(1)):
        raise ValueError("chi must lie in (0, 1]")
    return min(Fraction(1) / chi, Fraction(1) / pi, Fraction(1) + (Fraction(1) - pi) * delta / chi)


def bedroc_ceiling(alpha: float, pi: float, delta: float) -> float:
    """Exact sharp population ``BEDROC(alpha)`` ceiling given ``(pi, delta)``."""
    a = float(alpha)
    if a <= 0.0:
        raise ValueError(f"alpha must be positive, got {alpha}")
    p = _check_unit(pi, "pi", strict_low=True, strict_high=True)
    d = _check_unit(delta, "delta")
    i_max = (1.0 - math.exp(-a * p * d)) / (a * p) + (
        math.exp(-a * p * d) - math.exp(-a * (1.0 - (1.0 - p) * d))
    ) / a
    i_perf = (1.0 - math.exp(-a * p)) / (a * p)
    i_min = (math.exp(-a * (1.0 - p)) - math.exp(-a)) / (a * p)
    return (i_max - i_min) / (i_perf - i_min)


def discrete_tv(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    """Exact rational total variation distance ``(1/2) sum_i |p_i - q_i|``."""
    if len(p) != len(q) or not p:
        raise ValueError("p and q must have the same non-zero length")
    if any(x < 0 for x in p) or any(y < 0 for y in q):
        raise ValueError("probabilities must be non-negative")
    if sum(p) != Fraction(1) or sum(q) != Fraction(1):
        raise ValueError("distributions must sum to 1")
    return sum(abs(x - y) for x, y in zip(p, q, strict=True)) / 2


def discrete_auc(
    p: Sequence[Fraction], q: Sequence[Fraction], scores: Sequence[Fraction]
) -> Fraction:
    """Exact rational tie-averaged Mann-Whitney ROC-AUC for finite PMFs ``p, q`` and ``scores``."""
    if not (len(p) == len(q) == len(scores)) or not p:
        raise ValueError("p, q, and scores must have the same non-zero length")
    total = Fraction(0)
    for px, sx in zip(p, scores, strict=True):
        for qy, sy in zip(q, scores, strict=True):
            if sx > sy:
                total += px * qy
            elif sx == sy:
                total += px * qy / 2
    return total
