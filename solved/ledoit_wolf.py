"""Exact rational and numerical oracles for Ledoit-Wolf shrinkage and Marchenko-Pastur walls."""

from __future__ import annotations

import math
from fractions import Fraction


def ledoit_wolf_optimal(b2: Fraction, d2: Fraction) -> tuple[Fraction, Fraction]:
    """Return exact optimal shrinkage (alpha_star, min_risk) for R(a) = (1 - a)^2 b2 + a^2 d2."""
    if b2 <= 0 or d2 <= 0:
        raise ValueError("b2 and d2 must be positive")
    a_star = b2 / (b2 + d2)
    min_risk = b2 * d2 / (b2 + d2)
    return a_star, min_risk


def shrunk_condition_number(
    lmin: Fraction, lmax: Fraction, target_mu: Fraction, alpha: Fraction
) -> Fraction:
    """Return shrunk condition number ((1 - a) lmax + a mu) / ((1 - a) lmin + a mu)."""
    if lmin <= 0 or lmax <= lmin or not (lmin <= target_mu <= lmax) or not (0 < alpha < 1):
        raise ValueError("invalid eigenvalue or shrinkage inputs")
    one_m = Fraction(1, 1) - alpha
    return (one_m * lmax + alpha * target_mu) / (one_m * lmin + alpha * target_mu)


def marchenko_pastur_cond(gamma: float) -> float:
    """Return Marchenko-Pastur spectral condition ratio ((1 + sqrt(gamma))/(1 - sqrt(gamma)))^2."""
    if not (0.0 < gamma < 1.0):
        raise ValueError("gamma must lie in (0, 1)")
    sg = math.sqrt(gamma)
    return ((1.0 + sg) / (1.0 - sg)) ** 2


def regularized_lda_snr(delta: Fraction, eig_lam: Fraction, reg_alpha: Fraction) -> Fraction:
    """Return regularized Mahalanobis SNR delta^2 / (eig_lam + reg_alpha)."""
    if delta == 0 or eig_lam < 0 or reg_alpha <= 0:
        raise ValueError("require delta != 0, eig_lam >= 0, reg_alpha > 0")
    return (delta * delta) / (eig_lam + reg_alpha)
