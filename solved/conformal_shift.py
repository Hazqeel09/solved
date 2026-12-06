"""Exact rational certificates for weighted conformal prediction under covariate shift.

Matches the Lean 4 formalization in ``Formal.Stats.ConformalShift``:
- Finite-sample WCP coverage sandwich and calibration-quantile equivalence
- Exact WCP trivial-set (infinite interval) characterization p_k > alpha
- Kish effective-sample-size (n_eff) triviality-mass quadratic floor
  ``(alpha + sqrt(alpha^2 - 4 alpha + 4 / n_eff)) / 2`` (attained on an explicit family), the weaker
  linear floor ``(1 - alpha n_eff) / ((1 - alpha) n_eff)``, and the 1/alpha^2 threshold
- Finite-sample TV, Pinsker, and Bretagnolle-Huber weight-misspecification coverage floors
- Exact Kish-ESS vs. Pearson chi^2 divergence identity
- An independent exact oracle: coverage of weighted conformal prediction under covariate shift
  on a finite covariate space, by enumeration of all calibration/test samples
"""

from __future__ import annotations

import itertools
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


def triviality_floor_bounds(
    alpha: Fraction, neff: Fraction, scale: int = 10**12
) -> tuple[Fraction, Fraction]:
    """Rational bounds ``lo <= floor <= hi`` for the quadratic triviality-mass floor.

    ``floor = (alpha + sqrt(alpha^2 - 4 alpha + 4 / neff)) / 2`` is the larger root of
    ``m^2 - alpha m + alpha - 1/neff = 0``; it lower-bounds ``sum_{p_i > alpha} p_i`` whenever
    ``neff < 1 / alpha`` (and is replaced by 0 otherwise). Square roots use integer arithmetic.
    """
    if not (0 < alpha < 1) or neff < 1:
        raise ValueError("need 0 < alpha < 1 and neff >= 1")
    if not alpha * neff < 1:
        return Fraction(0), Fraction(0)
    disc = alpha**2 - 4 * alpha + 4 / neff
    root = math.isqrt((disc * scale * scale).numerator // (disc * scale * scale).denominator)
    return (alpha + Fraction(root, scale)) / 2, (alpha + Fraction(root + 1, scale)) / 2


def extremal_trivial_weights(alpha: Fraction, j: int) -> list[Fraction]:
    """Weights attaining the quadratic floor: one atom ``1 - j alpha`` and ``j`` atoms ``alpha``.

    Requires ``0 < alpha < 1``, ``j >= 0`` and ``alpha < 1 - j alpha``. The trivial mass is
    ``1 - j alpha`` and equals the quadratic floor at ``n_eff = 1 / ((1-j alpha)^2 + j alpha^2)``.
    """
    if not (0 < alpha < 1) or j < 0 or not alpha < 1 - j * alpha:
        raise ValueError("need 0 < alpha < 1, j >= 0 and alpha < 1 - j * alpha")
    return [1 - j * alpha] + [alpha] * j


def wcp_coverage_by_enumeration(
    calib_law: list[Fraction],
    test_law: list[Fraction],
    scores: list[Fraction],
    n_calib: int,
    alpha: Fraction,
) -> Fraction:
    """Exact coverage of weighted conformal prediction under covariate shift (Tibshirani et al.).

    Covariates take values in ``{0..m-1}``; calibration points are i.i.d. ``calib_law``, the test
    point has law ``test_law`` (likelihood ratio ``w = test_law / calib_law``), and the score of
    covariate ``x`` is ``scores[x]``. For every sample the weights are
    ``p_i = w(X_i) / sum_{j <= n+1} w(X_j)`` and the test score is covered iff it is at most the
    ``(1 - alpha)``-quantile of ``sum_{i <= n} p_i delta_{s_i} + p_{n+1} delta_{+inf}``. The result
    is the exact probability of coverage, by enumeration of all ``m^(n+1)`` samples; it does not use
    the closed forms of this module.
    """
    m = len(calib_law)
    if m == 0 or len(test_law) != m or len(scores) != m or n_calib < 0:
        raise ValueError("laws and scores must be nonempty and of equal length; n_calib >= 0")
    if sum(calib_law) != 1 or sum(test_law) != 1:
        raise ValueError("laws must sum to 1")
    if any(c <= 0 for c in calib_law) or any(t < 0 for t in test_law):
        raise ValueError("calib_law must be positive and test_law nonnegative")
    if not (0 < alpha < 1):
        raise ValueError("alpha must lie in (0, 1)")
    w = [t / c for t, c in zip(test_law, calib_law, strict=True)]
    covered = Fraction(0)
    for xs in itertools.product(range(m), repeat=n_calib + 1):
        prob = test_law[xs[-1]]
        for x in xs[:-1]:
            prob *= calib_law[x]
        if prob == 0:
            continue
        total_w = sum(w[x] for x in xs)
        weights = [w[x] / total_w for x in xs]
        mass_below = sorted(
            (scores[x], weights[i]) for i, x in enumerate(xs[:-1])
        )  # calibration atoms; the test atom sits at +infinity
        test_score = scores[xs[-1]]
        # quantile is infinite unless the calibration atoms alone reach 1 - alpha
        quantile = None
        acc = Fraction(0)
        for value, mass in mass_below:
            acc += mass
            if acc >= 1 - alpha:
                quantile = value
                break
        if quantile is None or test_score <= quantile:
            covered += prob
    return covered


@dataclass(frozen=True)
class WCPShiftReport:
    """Exact rational WCP coverage, Kish ESS, chi^2 shift, and triviality diagnostics."""

    quantile: Fraction
    coverage: Fraction
    p_max: Fraction
    kish_ess: Fraction
    chi2_from_unif: Fraction
    trivial_mass: Fraction
    linear_floor: Fraction
    quadratic_floor_lo: Fraction
    quadratic_floor_hi: Fraction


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
    lin_floor = (
        (1 - alpha * neff) / ((1 - alpha) * neff) if neff < Fraction(1, 1) / alpha else Fraction(0)
    )
    quad_lo, quad_hi = triviality_floor_bounds(alpha, neff)
    return WCPShiftReport(
        quantile=tstar,
        coverage=cov,
        p_max=p_max,
        kish_ess=neff,
        chi2_from_unif=chi2,
        trivial_mass=triv_mass,
        linear_floor=lin_floor,
        quadratic_floor_lo=quad_lo,
        quadratic_floor_hi=quad_hi,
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
