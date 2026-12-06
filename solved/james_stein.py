"""Gaussian shrinkage estimation: exact oracles and simulation helpers.

Exact (``Fraction``) computations: empirical-Bayes shrinkage risk, polynomial Gaussian
expectations (used to test Stein's lemma), target-encoding and pooled-variance formulas, and the
James-Stein estimators.  ``simulate_risks`` is a seeded Monte Carlo helper; its output is a
statistical sanity check and **not** a certificate.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
from typing import Sequence


def empirical_bayes_shrinkage(sig2: Fraction, prior_diff: Fraction) -> tuple[Fraction, Fraction]:
    """Return ``(alpha_star, optimal_mse)`` for ``R(a) = (1-a)^2 sig2 + a^2 prior_diff^2``."""
    if sig2 <= 0:
        raise ValueError("sig2 must be positive")
    d2 = prior_diff * prior_diff
    return sig2 / (sig2 + d2), sig2 * d2 / (sig2 + d2)


def shrinkage_mse(sig2: Fraction, prior_diff: Fraction, alpha: Fraction) -> Fraction:
    """Closed form ``(1-alpha)^2 sig2 + alpha^2 prior_diff^2`` of the MSE of ``(1-alpha)X + alpha mu0``."""
    if sig2 <= 0:
        raise ValueError("sig2 must be positive")
    return (1 - alpha) ** 2 * sig2 + alpha**2 * prior_diff**2


def gaussian_moment(theta: Fraction, sig2: Fraction, k: int) -> Fraction:
    """Exact ``E[X^k]`` for ``X ~ N(theta, sig2)``, by binomial expansion about the mean.

    Central moments: ``E[Z^j] = sig2^(j/2) (j-1)!!`` for even ``j``, ``0`` for odd ``j``.
    """
    if k < 0 or sig2 < 0:
        raise ValueError("require k >= 0 and sig2 >= 0")
    total = Fraction(0)
    for j in range(0, k + 1, 2):
        double_fact = 1
        for m in range(j - 1, 1, -2):
            double_fact *= m
        total += math.comb(k, j) * theta ** (k - j) * sig2 ** (j // 2) * double_fact
    return total


def poly_expectation(coeffs: Sequence[Fraction], theta: Fraction, sig2: Fraction) -> Fraction:
    """Exact ``E[g(X)]`` for ``g(x) = sum coeffs[k] x^k`` and ``X ~ N(theta, sig2)``."""
    return sum((c * gaussian_moment(theta, sig2, k) for k, c in enumerate(coeffs)), Fraction(0))


def poly_derivative(coeffs: Sequence[Fraction]) -> list[Fraction]:
    """Coefficients of ``g'``."""
    return [k * c for k, c in enumerate(coeffs)][1:] or [Fraction(0)]


def poly_times_shift(coeffs: Sequence[Fraction], theta: Fraction) -> list[Fraction]:
    """Coefficients of ``(x - theta) g(x)``."""
    out = [Fraction(0)] * (len(coeffs) + 1)
    for k, c in enumerate(coeffs):
        out[k + 1] += c
        out[k] -= theta * c
    return out


def stein_gap(coeffs: Sequence[Fraction], theta: Fraction, sig2: Fraction) -> Fraction:
    """``E[(X - theta) g(X)] - sig2 E[g'(X)]``; Stein's lemma says this is ``0``."""
    lhs = poly_expectation(poly_times_shift(coeffs, theta), theta, sig2)
    rhs = sig2 * poly_expectation(poly_derivative(coeffs), theta, sig2)
    return lhs - rhs


def james_stein_estimate(x: Sequence[Fraction], sig2: Fraction) -> list[Fraction]:
    """James-Stein estimate ``(1 - (d-2) sig2 / ||x||^2) x``; ``x = 0`` maps to ``0``."""
    if len(x) < 1 or sig2 <= 0:
        raise ValueError("require dimension >= 1 and sig2 > 0")
    s = sum((xi * xi for xi in x), Fraction(0))
    if s == 0:
        return [Fraction(0)] * len(x)
    c = Fraction(len(x) - 2) * sig2 / s
    return [(1 - c) * xi for xi in x]


def squared_error(est: Sequence[Fraction], theta: Sequence[Fraction]) -> Fraction:
    """``||est - theta||^2``."""
    if len(est) != len(theta):
        raise ValueError("length mismatch")
    return sum(((a - b) ** 2 for a, b in zip(est, theta)), Fraction(0))


def truncation_gain(y: Sequence[Fraction], theta: Sequence[Fraction], s: Fraction) -> Fraction:
    """``||s y - theta||^2 - ||0 y - theta||^2``: positive when truncating a negative factor
    helps pointwise (``s < 0``, ``y != 0``, ``<y, theta> >= 0``)."""
    if len(y) != len(theta):
        raise ValueError("length mismatch")
    sy = [s * yi for yi in y]
    zero = [Fraction(0)] * len(y)
    return squared_error(sy, theta) - squared_error(zero, theta)


def simulate_risks(theta: Sequence[float], sig2: float, n: int, seed: int) -> dict[str, float]:
    """Seeded Monte Carlo (non-certificate) for ``X ~ N(theta, sig2 I)``.

    Returns means and standard errors of: the MLE loss, the James-Stein loss, the paired
    difference ``JS - MLE``, and the residual ``loss_JS - (d sig2 - (d-2)^2 sig2^2 / ||X||^2)``
    whose expectation is zero by the James-Stein identity (Stein 1981).
    """
    d = len(theta)
    if d < 3 or sig2 <= 0 or n < 2:
        raise ValueError("require d >= 3, sig2 > 0, n >= 2")
    rng = random.Random(seed)
    sd = math.sqrt(sig2)
    diffs, resid, mle_losses, js_losses = [], [], [], []
    for _ in range(n):
        x = [t + rng.gauss(0.0, sd) for t in theta]
        s = sum(xi * xi for xi in x)
        c = (d - 2) * sig2 / s
        mle = sum((xi - t) ** 2 for xi, t in zip(x, theta))
        js = sum(((1 - c) * xi - t) ** 2 for xi, t in zip(x, theta))
        mle_losses.append(mle)
        js_losses.append(js)
        diffs.append(js - mle)
        resid.append(js - (d * sig2 - (d - 2) ** 2 * sig2**2 / s))

    def mean_se(v: list[float]) -> tuple[float, float]:
        m = sum(v) / len(v)
        var = sum((a - m) ** 2 for a in v) / (len(v) - 1)
        return m, math.sqrt(var / len(v))

    out = {}
    for name, v in (("mle", mle_losses), ("js", js_losses), ("diff", diffs), ("resid", resid)):
        out[name], out[name + "_se"] = mean_se(v)
    return out


def target_encoding_mse(
    n_count: Fraction, sig2: Fraction, tau2: Fraction, smooth_m: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return ``(mse_at_m, m_star, optimal_mse)`` for smoothed target encoding."""
    if min(n_count, sig2, tau2, smooth_m) <= 0:
        raise ValueError("all parameters must be positive")
    w = n_count / (n_count + smooth_m)
    mse = w * w * (sig2 / n_count) + (1 - w) ** 2 * tau2
    return mse, sig2 / tau2, (sig2 * tau2) / (n_count * tau2 + sig2)


def pooled_posterior_variance(
    prior_var: Fraction, obs_var: Fraction, n_count: Fraction
) -> Fraction:
    """Return the precision-weighted posterior variance ``1 / (1/vp + n/sig2)``."""
    if min(prior_var, obs_var, n_count) <= 0:
        raise ValueError("all parameters must be positive")
    return 1 / (1 / prior_var + n_count / obs_var)
