"""Finite-space Le Cam, Pinsker, Fano and Assouad minimax lower bounds.

Probability mass functions are sequences of ``Fraction``.  Exact quantities (total variation,
error probabilities, brute-force minimax risks) use rational arithmetic.  Quantities involving
``log`` and ``sqrt`` (mutual information, the Fano and Pinsker floors) are returned as
``mpmath.iv`` intervals, so inequalities against them can be decided rigorously.
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Sequence

from mpmath import iv

from .mpmath_scope import iv_workdps

Pmf = Sequence[Fraction]


def _check_pmf(p: Pmf, name: str = "p") -> None:
    if len(p) == 0:
        raise ValueError(f"{name} must be nonempty")
    if any(x < 0 for x in p):
        raise ValueError(f"{name} must be nonnegative")
    if sum(p, Fraction(0)) != 1:
        raise ValueError(f"{name} must sum to 1")


def _iv(x: Fraction):
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def total_variation(p: Pmf, q: Pmf) -> Fraction:
    """Exact total variation distance ``(1/2) sum |p - q|`` of two pmfs on one finite set."""
    _check_pmf(p, "p")
    _check_pmf(q, "q")
    if len(p) != len(q):
        raise ValueError("p and q must have equal length")
    return sum((abs(a - b) for a, b in zip(p, q)), Fraction(0)) / 2


@iv_workdps(40)
def kl_divergence(p: Pmf, q: Pmf):
    """``mpmath.iv`` enclosure of KL(p || q); requires ``q > 0`` wherever ``p > 0``."""
    _check_pmf(p, "p")
    _check_pmf(q, "q")
    if len(p) != len(q):
        raise ValueError("p and q must have equal length")
    total = iv.mpf(0)
    for a, b in zip(p, q):
        if a == 0:
            continue
        if b == 0:
            raise ValueError("KL undefined: q vanishes where p is positive")
        total += _iv(a) * iv.log(_iv(a) / _iv(b))
    return total


def lecam_tv_lower_bound(p: Pmf, q: Pmf, delta: Fraction) -> tuple[Fraction, Fraction]:
    """Return ``(TV(p, q), (delta/2)(1 - TV))``, Le Cam's two-point floor."""
    if delta <= 0:
        raise ValueError("delta must be positive")
    tv = total_variation(p, q)
    return tv, (delta / 2) * (1 - tv)


@iv_workdps(40)
def lecam_pinsker_floor(p: Pmf, q: Pmf):
    """Enclosure of ``1 - sqrt(KL(p||q)/2)``, a lower bound for the testing error sum."""
    kl = kl_divergence(p, q)
    return 1 - iv.sqrt(kl / 2)


def testing_error_sum(p: Pmf, q: Pmf, phi: Sequence[Fraction]) -> Fraction:
    """Exact ``sum (1 - phi) p + sum phi q`` for a randomized test ``phi : [0,1]``."""
    _check_pmf(p, "p")
    _check_pmf(q, "q")
    if len(p) != len(q) or len(phi) != len(p):
        raise ValueError("p, q and phi must have equal length")
    if any(f < 0 or f > 1 for f in phi):
        raise ValueError("phi must take values in [0, 1]")
    return sum(((1 - f) * a + f * b for f, a, b in zip(phi, p, q)), Fraction(0))


def optimal_testing_error_sum(p: Pmf, q: Pmf) -> Fraction:
    """Exact minimum of the testing error sum over all tests: ``sum min(p, q) = 1 - TV``."""
    _check_pmf(p, "p")
    _check_pmf(q, "q")
    if len(p) != len(q):
        raise ValueError("p and q must have equal length")
    return sum((min(a, b) for a, b in zip(p, q)), Fraction(0))


def _check_channel(channel: Sequence[Pmf]) -> tuple[int, int]:
    m = len(channel)
    if m < 2:
        raise ValueError("at least two hypotheses are required")
    n_obs = len(channel[0])
    for i, row in enumerate(channel):
        if len(row) != n_obs:
            raise ValueError("all rows must have the same length")
        _check_pmf(row, f"channel[{i}]")
    return m, n_obs


def mixture(channel: Sequence[Pmf]) -> list[Fraction]:
    """Uniform mixture ``(1/M) sum_i p_i`` of the rows of a channel."""
    m, n_obs = _check_channel(channel)
    return [sum((channel[i][y] for i in range(m)), Fraction(0)) / m for y in range(n_obs)]


@iv_workdps(40)
def mutual_information(channel: Sequence[Pmf]):
    """Enclosure of ``I = (1/M) sum_i KL(p_i || mixture)`` for a uniform label."""
    m, _ = _check_channel(channel)
    mix = mixture(channel)
    total = iv.mpf(0)
    for row in channel:
        total += kl_divergence(row, mix)
    return total / m


def average_error(channel: Sequence[Pmf], decision: Sequence[int]) -> Fraction:
    """Exact ``(1/M) sum_i P_i(decision(Y) != i)``."""
    m, n_obs = _check_channel(channel)
    if len(decision) != n_obs or any(not 0 <= d < m for d in decision):
        raise ValueError("decision must map each observation to a hypothesis index")
    err = sum(
        (channel[i][y] for i in range(m) for y in range(n_obs) if decision[y] != i),
        Fraction(0),
    )
    return err / m


def bayes_error(channel: Sequence[Pmf]) -> Fraction:
    """Exact minimum average error over all decision rules (the MAP rule)."""
    m, n_obs = _check_channel(channel)
    return 1 - sum((max(channel[i][y] for i in range(m)) for y in range(n_obs)), Fraction(0)) / m


def brute_force_bayes_error(channel: Sequence[Pmf]) -> Fraction:
    """Minimum average error by enumerating every decision rule (independent oracle)."""
    m, n_obs = _check_channel(channel)
    return min(average_error(channel, d) for d in itertools.product(range(m), repeat=n_obs))


@iv_workdps(40)
def fano_error_floor(channel: Sequence[Pmf]):
    """Enclosure of Fano's floor ``1 - (I + ln 2)/ln M`` for the channel's average error."""
    m, _ = _check_channel(channel)
    info = mutual_information(channel)
    return 1 - (info + iv.log(iv.mpf(2))) / iv.log(iv.mpf(m))


def hypercube_risk(
    laws: dict[tuple[int, ...], Pmf], estimator: Sequence[tuple[int, ...]], omega: tuple[int, ...]
) -> Fraction:
    """Exact Hamming risk ``E_omega #{j : estimator(Y)_j != omega_j}``."""
    law = laws[omega]
    return sum(
        (law[y] * sum(1 for a, b in zip(estimator[y], omega) if a != b) for y in range(len(law))),
        Fraction(0),
    )


def product_bernoulli_laws(d: int, eps: Fraction) -> dict[tuple[int, ...], list[Fraction]]:
    """Laws ``P_omega`` on ``{0,1}^d`` (indexed lexicographically) with independent
    coordinates ``Y_j ~ Bernoulli(1/2 + (-1)^omega_j eps)``."""
    if d < 1 or not Fraction(0) < eps < Fraction(1, 2):
        raise ValueError("require d >= 1 and 0 < eps < 1/2")
    cube = list(itertools.product((0, 1), repeat=d))
    laws = {}
    for om in cube:
        pm = []
        for y in cube:
            pr = Fraction(1)
            for j in range(d):
                p1 = Fraction(1, 2) + (eps if om[j] == 0 else -eps)
                pr *= p1 if y[j] == 1 else 1 - p1
            pm.append(pr)
        laws[om] = pm
    return laws


def minimax_hamming_risk(laws: dict[tuple[int, ...], Pmf], d: int) -> Fraction:
    """Exact minimax Hamming risk over all deterministic estimators ``Y -> {0,1}^d``."""
    cube = list(itertools.product((0, 1), repeat=d))
    n_obs = len(next(iter(laws.values())))
    best = None
    for est in itertools.product(cube, repeat=n_obs):
        worst = max(hypercube_risk(laws, est, om) for om in cube)
        best = worst if best is None else min(best, worst)
    assert best is not None
    return best


def assouad_floor(d: int, delta: Fraction) -> Fraction:
    """Assouad's floor ``(d/2) delta`` where ``delta <= 1 - TV`` between neighbouring laws."""
    if d < 1:
        raise ValueError("d must be at least 1")
    return Fraction(d, 2) * delta


def iid_tv_bernoulli(a: Fraction, b: Fraction, n: int) -> Fraction:
    """Exact TV between ``Bernoulli(a)^n`` and ``Bernoulli(b)^n`` (sufficient statistic: count)."""
    if n < 0 or not (0 <= a <= 1 and 0 <= b <= 1):
        raise ValueError("require n >= 0 and a, b in [0, 1]")
    from math import comb

    total = Fraction(0)
    for k in range(n + 1):
        pa = comb(n, k) * a**k * (1 - a) ** (n - k)
        pb = comb(n, k) * b**k * (1 - b) ** (n - k)
        total += abs(pa - pb)
    return total / 2


def sample_wall_lower_bound(kappa: Fraction, delta: Fraction) -> Fraction:
    """Lower bound ``1/(2 kappa delta^2)`` on the number of samples needed to test with total
    error at most 1/2 when ``KL(p||q) <= kappa delta^2``."""
    if kappa <= 0 or delta <= 0:
        raise ValueError("kappa and delta must be positive")
    return 1 / (2 * kappa * delta * delta)
