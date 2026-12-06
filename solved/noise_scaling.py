"""Exact oracles for diagonal-smoother (ridge) risk, Mallows C_p, effective df, and scaling facts.

Noise is modelled on a finite probability space: each coordinate takes values in a finite set with
given probabilities, and *joint* outcomes are enumerated explicitly (so risk and RSS are computed
from their definitions, with no closed form).
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import product
from typing import Sequence

Frac = Fraction


def ridge_h(s: Frac, lam: Frac) -> Frac:
    """Ridge shrinkage s^2 / (s^2 + lam), with the convention 0 for s = 0 and lam = 0."""
    if lam < 0:
        raise ValueError("lam must be nonnegative")
    d = s * s + lam
    return Frac(0) if d == 0 else s * s / d


def ridge_effective_df(singular_vals: Sequence[Fraction], lam: Fraction) -> Fraction:
    """Ridge effective degrees of freedom tr H = sum s_i^2 / (s_i^2 + lam), lam > 0."""
    if lam <= 0:
        raise ValueError("lam must be positive")
    return sum((ridge_h(s, lam) for s in singular_vals), Frac(0))


def enumerate_noise(
    laws: Sequence[Sequence[tuple[Fraction, Fraction]]],
) -> list[tuple[Fraction, tuple[Fraction, ...]]]:
    """Product law of independent coordinates; each law is a list of (value, probability)."""
    out = []
    for combo in product(*laws):
        prob = Frac(1)
        for _, w in combo:
            prob *= w
        out.append((prob, tuple(v for v, _ in combo)))
    if sum((w for w, _ in out), Frac(0)) != 1:
        raise ValueError("coordinate laws must each sum to 1")
    return out


def brute_force_risk_rss(
    outcomes: Sequence[tuple[Fraction, tuple[Fraction, ...]]],
    h: Sequence[Fraction],
    mu: Sequence[Fraction],
) -> tuple[Fraction, Fraction]:
    """(E||h*y - mu||^2, E||y - h*y||^2) with y = mu + eps, summed over the joint outcomes."""
    if not (len(h) == len(mu)):
        raise ValueError("length mismatch")
    risk = Frac(0)
    rss = Frac(0)
    for prob, eps in outcomes:
        if len(eps) != len(h):
            raise ValueError("outcome length mismatch")
        y = [m + e for m, e in zip(mu, eps)]
        risk += prob * sum(((hi * yi - mi) ** 2 for hi, yi, mi in zip(h, y, mu)), Frac(0))
        rss += prob * sum(((yi - hi * yi) ** 2 for hi, yi in zip(h, y)), Frac(0))
    return risk, rss


def smoother_risk_formula(
    sig2: Fraction, h: Sequence[Fraction], mu: Sequence[Fraction]
) -> Fraction:
    """sigma^2 sum h^2 + sum (1-h)^2 mu^2."""
    return sum((sig2 * a * a + (1 - a) ** 2 * m * m for a, m in zip(h, mu)), Frac(0))


def smoother_rss_formula(sig2: Fraction, h: Sequence[Fraction], mu: Sequence[Fraction]) -> Fraction:
    """sum (1-h)^2 (sigma^2 + mu^2)."""
    return sum(((1 - a) ** 2 * (sig2 + m * m) for a, m in zip(h, mu)), Frac(0))


def mallows_cp_value(rss: Fraction, sig2: Fraction, df: Fraction, n: int) -> Fraction:
    """Mallows C_p in the covariance-penalty form RSS + 2 sigma^2 df - n sigma^2."""
    if sig2 <= 0 or n < 0:
        raise ValueError("sig2 > 0 and n >= 0 required")
    return rss + 2 * sig2 * df - n * sig2


def ridge_coord_risk(sig2: Fraction, s: Fraction, theta: Fraction, lam: Fraction) -> Fraction:
    """Coordinate in-sample ridge risk sigma^2 h^2 + (1-h)^2 (s theta)^2."""
    h = ridge_h(s, lam)
    return sig2 * h * h + (1 - h) ** 2 * (s * theta) ** 2


def ridge_improves_criterion(sig2: Fraction, s: Fraction, theta: Fraction, lam: Fraction) -> bool:
    """Per-coordinate ridge-vs-OLS criterion (Hoerl-Kennard canonical form) lam (s^2 theta^2 - sigma^2) < 2 sigma^2 s^2 (s != 0, lam > 0)."""
    if s == 0 or lam <= 0:
        raise ValueError("requires s != 0 and lam > 0")
    return lam * (s * s * theta * theta - sig2) < 2 * sig2 * s * s


def chinchilla_symmetric_floor(
    coeff_a: float, coeff_b: float, compute_c: float, alpha: float
) -> float:
    """AM-GM floor 2 sqrt(A B) (C/6)^(-alpha/2) of A N^-alpha + B P^-alpha on 6 N P = C (float)."""
    if min(coeff_a, coeff_b, compute_c, alpha) <= 0.0:
        raise ValueError("all parameters must be positive")
    return 2.0 * math.sqrt(coeff_a * coeff_b) * ((compute_c / 6.0) ** (-alpha / 2.0))


def chinchilla_loss(a: Fraction, b: Fraction, alpha_int: int, n: Fraction, p: Fraction) -> Fraction:
    """A N^-alpha + B P^-alpha for an integer exponent alpha (exact)."""
    if min(a, b, n, p) <= 0 or alpha_int < 1:
        raise ValueError("positive A, B, N, P and integer alpha >= 1 required")
    return a / n**alpha_int + b / p**alpha_int


def noise_overfit_delta(
    n_samples: Fraction, sigma_sq: Fraction, df1: Fraction, df2: Fraction
) -> Fraction:
    """Excess noise term sigma^2 (df2 - df1) / N of the assumed form E0 + B2 + sigma^2 df / N."""
    if n_samples <= 0 or sigma_sq <= 0 or df2 <= df1:
        raise ValueError("require n_samples > 0, sigma_sq > 0, and df2 > df1")
    return sigma_sq * (df2 - df1) / n_samples
