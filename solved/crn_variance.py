"""Exact (Fraction) oracles for paired-seed variance reduction on finite probability spaces.

A finite probability space is a sequence of nonnegative `Fraction` weights summing to 1; a random
variable is a sequence of `Fraction` values of the same length.  Everything here is computed by
direct enumeration, so tests can compare closed forms against the definitions.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from typing import Hashable, Sequence

Frac = Fraction


def check_space(p: Sequence[Fraction]) -> None:
    """Validate that `p` is a finite probability mass function."""
    if not p or any(w < 0 for w in p) or sum(p, Frac(0)) != 1:
        raise ValueError("weights must be nonempty, nonnegative and sum to 1")


def expect(p: Sequence[Fraction], f: Sequence[Fraction]) -> Fraction:
    """E[f] = sum p_i f_i."""
    check_space(p)
    if len(f) != len(p):
        raise ValueError("length mismatch")
    return sum((w * v for w, v in zip(p, f)), Frac(0))


def covariance(p: Sequence[Fraction], f: Sequence[Fraction], g: Sequence[Fraction]) -> Fraction:
    """Cov(f, g) = E[(f - E f)(g - E g)], from the definition."""
    mf, mg = expect(p, f), expect(p, g)
    return sum((w * (a - mf) * (b - mg) for w, a, b in zip(p, f, g)), Frac(0))


def variance(p: Sequence[Fraction], f: Sequence[Fraction]) -> Fraction:
    """Var(f) = E[(f - E f)^2]."""
    return covariance(p, f, f)


def independent_difference_variance(
    p: Sequence[Fraction], f: Sequence[Fraction], g: Sequence[Fraction]
) -> Fraction:
    """Var(f(U) - g(U')) for independent U, U' ~ p, by enumerating the product space."""
    check_space(p)
    n = len(p)
    pp = [p[i] * p[j] for i in range(n) for j in range(n)]
    d = [f[i] - g[j] for i in range(n) for j in range(n)]
    return variance(pp, d)


def paired_difference_variance(
    p: Sequence[Fraction], f: Sequence[Fraction], g: Sequence[Fraction]
) -> Fraction:
    """Var(f(U) - g(U)) with common random numbers (same sample point)."""
    return variance(p, [a - b for a, b in zip(f, g)])


def independent_pair_mean_variance(p: Sequence[Fraction], f: Sequence[Fraction]) -> Fraction:
    """Var((f(U) + f(U'))/2) for independent U, U' ~ p, by enumerating the product space."""
    check_space(p)
    n = len(p)
    pp = [p[i] * p[j] for i in range(n) for j in range(n)]
    m = [(f[i] + f[j]) / 2 for i in range(n) for j in range(n)]
    return variance(pp, m)


def antithetic_pair_mean_variance(
    p: Sequence[Fraction], f: Sequence[Fraction], sigma: Sequence[int]
) -> Fraction:
    """Var((f(U) + f(sigma(U)))/2); `sigma` must be an involution preserving `p`."""
    check_space(p)
    n = len(p)
    if sorted(sigma) != list(range(n)) or any(sigma[sigma[i]] != i for i in range(n)):
        raise ValueError("sigma must be an involution of range(n)")
    if any(p[sigma[i]] != p[i] for i in range(n)):
        raise ValueError("sigma must preserve the weights")
    return variance(p, [(f[i] + f[sigma[i]]) / 2 for i in range(n)])


def stratum_stats(
    p: Sequence[Fraction], strata: Sequence[Hashable], f: Sequence[Fraction]
) -> dict[Hashable, tuple[Fraction, Fraction, Fraction]]:
    """Return {stratum: (weight, mean, variance)} (mean = variance = 0 for weight 0)."""
    check_space(p)
    out: dict[Hashable, tuple[Fraction, Fraction, Fraction]] = {}
    for s in set(strata):
        idx = [i for i in range(len(p)) if strata[i] == s]
        w = sum((p[i] for i in idx), Frac(0))
        if w == 0:
            out[s] = (Frac(0), Frac(0), Frac(0))
            continue
        m = sum((p[i] * f[i] for i in idx), Frac(0)) / w
        v = sum((p[i] * (f[i] - m) ** 2 for i in idx), Frac(0)) / w
        out[s] = (w, m, v)
    return out


def total_variance_parts(
    p: Sequence[Fraction], strata: Sequence[Hashable], f: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Return (within, between) = (sum w_i V_i, sum w_i (m_i - mean)^2)."""
    mu = expect(p, f)
    st = stratum_stats(p, strata, f)
    within = sum((w * v for w, _, v in st.values()), Frac(0))
    between = sum((w * (m - mu) ** 2 for w, m, _ in st.values() if w != 0), Frac(0))
    return within, between


def stratified_sampling_variance(
    p: Sequence[Fraction],
    strata: Sequence[Hashable],
    f: Sequence[Fraction],
    draws: dict[Hashable, int],
) -> Fraction:
    """Exact variance of the stratified estimator sum_i w_i * (mean of draws[i] iid draws in i).

    Computed by enumerating every joint outcome of all draws (so keep the space small).
    """
    check_space(p)
    st = stratum_stats(p, strata, f)
    keys = [s for s in st if st[s][0] != 0]
    for s in keys:
        if draws.get(s, 0) < 1:
            raise ValueError("every stratum of positive weight needs at least one draw")
    cells = []  # list of (stratum, index list, conditional weights)
    for s in keys:
        idx = [i for i in range(len(p)) if strata[i] == s and p[i] != 0]
        for _ in range(draws[s]):
            cells.append((s, idx))
    outcomes = product(*[c[1] for c in cells])
    total_w: list[Fraction] = []
    values: list[Fraction] = []
    for out in outcomes:
        prob = Frac(1)
        acc = {s: Frac(0) for s in keys}
        for (s, _), i in zip(cells, out):
            prob *= p[i] / st[s][0]
            acc[s] += f[i]
        est = sum((st[s][0] * acc[s] / draws[s] for s in keys), Frac(0))
        total_w.append(prob)
        values.append(est)
    return variance(total_w, values)


def crn_difference_variance(
    sigma_x: Fraction, sigma_y: Fraction, rho: Fraction
) -> tuple[Fraction, Fraction]:
    """Scalar form: (v_independent, v_crn) = (sx^2 + sy^2, sx^2 + sy^2 - 2 rho sx sy)."""
    if sigma_x <= 0 or sigma_y <= 0 or rho < -1 or rho > 1:
        raise ValueError("require sigma > 0 and rho in [-1, 1]")
    v_ind = sigma_x * sigma_x + sigma_y * sigma_y
    v_crn = v_ind - Fraction(2, 1) * rho * sigma_x * sigma_y
    return v_ind, v_crn


def antithetic_mean_variance(sigma: Fraction, rho: Fraction) -> Fraction:
    """Scalar form: variance (1 + rho) sigma^2 / 2 of the mean of two equal-variance draws."""
    if sigma <= 0 or rho < -1 or rho > 1:
        raise ValueError("require sigma > 0 and rho in [-1, 1]")
    return (Fraction(1, 1) + rho) * sigma * sigma / Fraction(2, 1)


def seat_swapped_diff(mu_a: Fraction, mu_b: Fraction, seat_bias: Fraction) -> Fraction:
    """Mean of the two mirrored-seat differences; the seat bias cancels identically."""
    d1 = (mu_a + seat_bias) - (mu_b - seat_bias)
    d2 = (mu_a - seat_bias) - (mu_b + seat_bias)
    return (d1 + d2) / Fraction(2, 1)


def stratified_variance_decomp(
    weights: Sequence[Fraction], means: Sequence[Fraction], within_vars: Sequence[Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (within, between, total) of the law of total variance from stratum summaries."""
    if not weights or not (len(weights) == len(means) == len(within_vars)):
        raise ValueError("nonempty equal-length sequences required")
    if any(w < 0 for w in weights) or sum(weights, Fraction(0, 1)) != 1:
        raise ValueError("weights must be nonnegative and sum to 1")
    grand_mean = sum(w * m for w, m in zip(weights, means))
    within = sum(w * v for w, v in zip(weights, within_vars))
    between = sum(w * (m - grand_mean) ** 2 for w, m in zip(weights, means))
    return within, between, within + between
