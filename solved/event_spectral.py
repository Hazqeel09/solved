"""Aliasing, jitter attenuation, Poisson clutter, and sequential-test (Wald) oracles."""

from __future__ import annotations

import itertools
import math
from fractions import Fraction


def nyquist_folded_alias(f_true: Fraction, f_sample: Fraction) -> Fraction:
    """Exact Nyquist folded alias f_s - f_true for f_s/2 < f_true < f_s."""
    if f_sample <= 0 or not (f_sample / 2 < f_true < f_sample):
        raise ValueError("must satisfy f_sample > 0 and f_sample / 2 < f_true < f_sample")
    return f_sample - f_true


def jitter_phasor_attenuation(f0: float, sigma_t: float) -> float:
    """Exact Gaussian timestamp-jitter phasor attenuation exp(-2 pi^2 f0^2 sigma_t^2)."""
    if f0 <= 0.0 or sigma_t < 0.0:
        raise ValueError("f0 must be positive and sigma_t non-negative")
    return math.exp(-2.0 * (math.pi**2) * (f0**2) * (sigma_t**2))


def max_jitter_for_attenuation(f0: float, delta: float) -> float:
    """Exact jitter ceiling sqrt(-ln(1 - delta)) / (sqrt(2) * pi * f0)."""
    if f0 <= 0.0 or not (0.0 < delta < 1.0):
        raise ValueError("f0 must be positive and delta strictly in (0, 1)")
    return math.sqrt(-math.log(1.0 - delta)) / (math.sqrt(2.0) * math.pi * f0)


def poisson_kl_rate(lambda1: float, lambda0: float) -> float:
    """Exact per-unit-time Poisson KL divergence rate lambda1 ln(lambda1/lambda0) - lambda1 + lambda0."""
    if lambda1 <= 0.0 or lambda0 <= 0.0:
        raise ValueError("rates must be strictly positive")
    return lambda1 * math.log(lambda1 / lambda0) - lambda1 + lambda0


def wald_stopping_lower_bounds(alpha: float, beta: float, d_kl: float) -> tuple[float, float]:
    """Return (ln2_floor, binary_KL_floor) on E[T_stop]."""
    if not (0.0 < alpha < 1.0) or not (0.0 < beta < 1.0) or alpha + beta >= 1.0 or d_kl <= 0.0:
        raise ValueError("must satisfy alpha, beta in (0,1), alpha + beta < 1, and d_kl > 0")
    d_bin = (1.0 - beta) * math.log((1.0 - beta) / alpha) + beta * math.log(beta / (1.0 - alpha))
    ln2_floor = ((1.0 - beta) * math.log(1.0 / alpha) - math.log(2.0)) / d_kl
    return ln2_floor, d_bin / d_kl


# ---------------------------------------------------------------------------
# Discrete aliasing on N uniform samples
# ---------------------------------------------------------------------------


def alias_class(k: int, n_samples: int) -> int:
    """Residue of integer frequency ``k`` modulo ``n_samples`` (its alias class on N samples)."""
    if n_samples <= 0:
        raise ValueError("n_samples must be positive")
    return k % n_samples


def are_aliased(k1: int, k2: int, n_samples: int) -> bool:
    """True iff exp(2 pi i k n / N) agree for all n, i.e. k1 == k2 (mod N)."""
    return alias_class(k1, n_samples) == alias_class(k2, n_samples)


# ---------------------------------------------------------------------------
# Sequential sampling: stopped-law expectations (finite alphabet, bounded horizon)
# ---------------------------------------------------------------------------


def _check_pmf(q: tuple[Fraction, ...]) -> None:
    if not q or any(x < 0 for x in q) or sum(q) != 1:
        raise ValueError("q must be a probability mass function (nonnegative, sums to 1)")


def tree_expectation(q, stop, horizon: int, f, hist: tuple[int, ...] = ()):
    """Backward-induction expectation of ``f(stopped history)``.

    Mirrors ``seqE`` in the Lean module: with fuel 0 return ``f(hist)``, otherwise stop if
    ``stop(hist)`` else average over the next symbol.  Histories are newest-first.
    """
    _check_pmf(q)
    if horizon < 0:
        raise ValueError("horizon must be nonnegative")
    if horizon == 0 or stop(hist):
        return f(hist)
    return sum(q[x] * tree_expectation(q, stop, horizon - 1, f, (x,) + hist) for x in range(len(q)))


def brute_force_expectation(q, stop, horizon: int, f):
    """Independent oracle: enumerate all ``horizon``-tuples under the product law.

    For each full sequence, truncate at the first prefix where ``stop`` holds (or at the horizon)
    and average ``f`` of the stopped history (newest-first) against the product probability.
    """
    _check_pmf(q)
    if horizon < 0:
        raise ValueError("horizon must be nonnegative")
    total = Fraction(0)
    for seq in itertools.product(range(len(q)), repeat=horizon):
        prob = Fraction(1)
        for x in seq:
            prob *= q[x]
        n = 0
        while n < horizon and not stop(tuple(reversed(seq[:n]))):
            n += 1
        total += prob * f(tuple(reversed(seq[:n])))
    return total


def wald_identity_residual(q, z, stop, horizon: int) -> Fraction:
    """``E[S_tau] - mu E[tau]`` for rational increments ``z`` (zero by Wald's identity)."""
    mu = sum(q[x] * z[x] for x in range(len(q)))
    e_s = tree_expectation(q, stop, horizon, lambda h: sum((z[x] for x in h), Fraction(0)))
    e_n = tree_expectation(q, stop, horizon, lambda h: Fraction(len(h)))
    return e_s - mu * e_n
