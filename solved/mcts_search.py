"""Exact rational and floating-point oracles for UCB1 pull ceilings, alpha-beta, and verifiers."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def ucb_suboptimal_pull_ceiling(c: Fraction, log_t: Fraction, gap: Fraction) -> Fraction:
    """Exact UCB1 deterministic pull threshold 4 c^2 ln(T) / Delta^2."""
    if c <= 0 or log_t < 0 or gap <= 0:
        raise ValueError("require c > 0, log_t >= 0, gap > 0")
    return 4 * c * c * log_t / (gap * gap)


def bandit_pseudo_regret(pulls: Sequence[Fraction], means: Sequence[Fraction]) -> Fraction:
    """Exact pseudo-regret sum n_i * (mu* - mu_i)."""
    if len(pulls) == 0 or len(pulls) != len(means):
        raise ValueError("pulls and means must be non-empty and share length")
    if any(n < 0 for n in pulls):
        raise ValueError("pull counts must be nonnegative")
    mu_star = max(means)
    return sum((n * (mu_star - mu) for n, mu in zip(pulls, means, strict=True)), Fraction(0))


def rollout_discount_tail_bound(
    gamma: Fraction, r_max: Fraction, depth: int, horizon_k: int | None = None
) -> Fraction:
    """Exact finite- or infinite-horizon discounted rollout truncation tail ceiling."""
    if not (0 <= gamma < 1) or r_max < 0 or depth < 0:
        raise ValueError("require gamma in [0, 1), r_max >= 0, depth >= 0")
    inf_bound = r_max * (gamma**depth) / (1 - gamma)
    if horizon_k is None:
        return inf_bound
    if horizon_k < 0:
        raise ValueError("horizon_k must be nonnegative")
    return inf_bound * (1 - gamma**horizon_k)


def verifier_posterior_precision(
    base_rate: Fraction, tpr: Fraction, fpr: Fraction
) -> tuple[Fraction, bool]:
    """Return (posterior precision p*alpha/(p*alpha + (1-p)*beta), strictly lifts base rate)."""
    if not (0 < base_rate < 1) or tpr <= 0 or fpr < 0:
        raise ValueError("require base_rate in (0, 1), tpr > 0, fpr >= 0")
    num = base_rate * tpr
    den = num + (1 - base_rate) * fpr
    precision = num / den
    return precision, precision > base_rate
