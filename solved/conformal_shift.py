"""Exact rational certificates for weighted conformal prediction under covariate shift.

Matches the Lean 4 formalization in ``Formal.Stats.ConformalShift``:
- Finite-sample WCP coverage sandwich and calibration-quantile equivalence
- Exact WCP trivial-set (infinite interval) characterization p_k > alpha
- Sharp Kish effective-sample-size (n_eff) triviality-mass lower bound and 1/alpha^2 threshold
- Finite-sample TV, Pinsker, and Bretagnolle-Huber weight-misspecification coverage floors
- Exact Kish-ESS vs. Pearson chi^2 divergence identity
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def normalize_weights(weights: list[Fraction]) -> list[Fraction]:
    """Normalize strictly positive rational importance weights to sum to 1."""
    if not weights or any(w <= 0 for w in weights):
        raise ValueError("weights must be nonempty and strictly positive")
    total = sum(weights, Fraction(0))
    return [w / total for w in weights]


def wcp_quantile_exact(probs: list[Fraction], scores: list[Fraction], alpha: Fraction) -> Fraction:
    """Exact weighted (1 - alpha)-quantile min {s_m : sum_{s_i <= s_m} p_i >= 1 - alpha}."""
    if not probs or len(probs) != len(scores):
        raise ValueError("probs and scores must be nonempty and equal length")
    if sum(probs) != 1 or any(p < 0 for p in probs):
        raise ValueError("probs must be nonnegative and sum to 1")
    if not (0 <= alpha < 1):
        raise ValueError("alpha must satisfy 0 <= alpha < 1")
    target = 1 - alpha
    for cand in sorted(set(scores)):
        cdf = sum(p for p, s in zip(probs, scores, strict=True) if s <= cand)
        if cdf >= target:
            return cand
    return max(scores)


@dataclass(frozen=True)
class WCPShiftReport:
    """Exact rational WCP coverage, Kish ESS, chi^2 shift, and triviality diagnostics."""

    quantile: Fraction
    coverage: Fraction
    p_max: Fraction
    kish_ess: Fraction
    chi2_from_unif: Fraction
    trivial_mass: Fraction
    trivial_mass_floor: Fraction


def evaluate_wcp_exact(
    probs: list[Fraction],
    scores: list[Fraction],
    alpha: Fraction,
) -> WCPShiftReport:
    """Compute exact finite-sample WCP coverage, Kish ESS, chi^2, and trivial-set floor."""
    if not probs or len(probs) != len(scores):
        raise ValueError("probs and scores must be nonempty and equal length")
    if sum(probs) != 1 or any(p < 0 for p in probs):
        raise ValueError("probs must be nonnegative and sum to 1")
    if not (0 < alpha < 1):
        raise ValueError("alpha must lie in (0, 1)")
    tstar = wcp_quantile_exact(probs, scores, alpha)
    cov = sum(p for p, s in zip(probs, scores, strict=True) if s <= tstar)
    p_max = max(probs)
    sum_sq = sum(p**2 for p in probs)
    neff = Fraction(1, 1) / sum_sq
    m = len(probs)
    chi2 = Fraction(m) * sum((p - Fraction(1, m)) ** 2 for p in probs)
    triv_mass = sum(p for p in probs if p > alpha)
    triv_floor = (
        (1 - alpha * neff) / ((1 - alpha) * neff) if neff < Fraction(1, 1) / alpha else Fraction(0)
    )
    return WCPShiftReport(
        quantile=tstar,
        coverage=cov,
        p_max=p_max,
        kish_ess=neff,
        chi2_from_unif=chi2,
        trivial_mass=triv_mass,
        trivial_mass_floor=triv_floor,
    )


def misspecified_wcp_bounds(
    p_true: list[Fraction],
    p_hat: list[Fraction],
    scores: list[Fraction],
    alpha: Fraction,
) -> tuple[Fraction, Fraction, float, float]:
    """Return (true_cov, tv_floor, pinsker_floor, bh_floor) under estimated weights p_hat."""
    if len(p_true) != len(p_hat) or len(p_true) != len(scores) or not p_true:
        raise ValueError("p_true, p_hat, and scores must be nonempty and equal length")
    if (
        sum(p_true) != 1
        or sum(p_hat) != 1
        or any(p <= 0 for p in p_hat)
        or any(p < 0 for p in p_true)
    ):
        raise ValueError("p_true must be >= 0, p_hat > 0, both summing to 1")
    t_hat = wcp_quantile_exact(p_hat, scores, alpha)
    true_cov = sum(p for p, s in zip(p_true, scores, strict=True) if s <= t_hat)
    tv = sum(abs(pt - ph) for pt, ph in zip(p_true, p_hat, strict=True)) / 2
    kl = sum(
        float(pt) * math.log(float(pt / ph)) for pt, ph in zip(p_true, p_hat, strict=True) if pt > 0
    )
    tv_floor = 1 - alpha - tv
    pinsker_floor = float(1 - alpha) - math.sqrt(kl / 2.0)
    bh_floor = float(1 - alpha) - math.sqrt(1.0 - math.exp(-kl))
    return true_cov, tv_floor, pinsker_floor, bh_floor
