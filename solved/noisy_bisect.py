"""Exact finite-space oracles for noiseless search, betting test martingales and e-value peeking.

A *law* is a list of ``(probability, value)`` pairs with Fraction probabilities summing to one.
Histories are enumerated exhaustively (``|law|**n`` sequences), so every probability and
expectation below is exact unless an ``mpmath.iv`` interval is returned (logarithms).
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from functools import lru_cache
from typing import Callable, Sequence

from mpmath import iv

Law = Sequence[tuple[Fraction, Fraction]]
Bet = Callable[[tuple], Fraction]


def check_law(law: Law) -> None:
    """Validate that ``law`` is a probability distribution with at least one atom."""
    if not law:
        raise ValueError("law must be nonempty")
    if any(p < 0 for p, _ in law) or sum((p for p, _ in law), Fraction(0)) != 1:
        raise ValueError("probabilities must be nonnegative and sum to 1")


def bisect_queries_needed(n_items: int) -> int:
    """Least ``k`` with ``n_items <= 2**k`` (the bisection query count ``ceil(log2 n)``)."""
    if n_items < 1:
        raise ValueError("n_items must be at least 1")
    return (n_items - 1).bit_length()


@lru_cache(maxsize=None)
def min_worst_case_queries(n_items: int) -> int:
    """Optimal worst-case number of arbitrary yes/no queries to find one of ``n_items``.

    Dynamic programming over all splits of the candidate set (independent of the formula
    ``ceil(log2 n)``): ``f(1) = 0``, ``f(n) = 1 + min_a max(f(a), f(n - a))``.
    """
    if n_items < 1:
        raise ValueError("n_items must be at least 1")
    if n_items == 1:
        return 0
    return 1 + min(
        max(min_worst_case_queries(a), min_worst_case_queries(n_items - a))
        for a in range(1, n_items)
    )


def log_wealth_gap(u: Fraction):
    """Interval enclosure of ``log(1 + u) - (u - u**2)`` for rational ``u >= -1/2``."""
    u = Fraction(u)
    if u < Fraction(-1, 2):
        raise ValueError("u must satisfy u >= -1/2")
    uu = iv.mpf(u.numerator) / iv.mpf(u.denominator)
    return iv.log(1 + uu) - (uu - uu * uu)


def _sequences(law: Law, n: int):
    """All length-``n`` outcome sequences with their probabilities (newest first)."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    for combo in itertools.product(range(len(law)), repeat=n):
        prob = Fraction(1)
        for i in combo:
            prob *= law[i][0]
        yield prob, tuple(law[i][1] for i in combo)


def wealth_of(history: Sequence[Fraction], mu: Fraction, bet: Bet) -> Fraction:
    """Wealth ``prod (1 + b(past) * (y - mu))`` for a chronological outcome sequence.

    ``bet`` receives the past outcomes as a tuple, newest first (the Lean convention).
    """
    wealth = Fraction(1)
    for i, y in enumerate(history):
        past = tuple(reversed(history[:i]))
        factor = 1 + bet(past) * (y - mu)
        if factor < 0:
            raise ValueError("bet makes the wealth negative")
        wealth *= factor
    return wealth


def wealth_enumeration(law: Law, mu: Fraction, bet: Bet, n: int) -> list[tuple[Fraction, Fraction]]:
    """List of ``(probability, K_n)`` over all length-``n`` histories (exact)."""
    check_law(law)
    return [(p, wealth_of(h, mu, bet)) for p, h in _sequences(law, n)]


def law_mean(law: Law) -> Fraction:
    """Mean of the law."""
    check_law(law)
    return sum((p * v for p, v in law), Fraction(0))


def expected_wealth(law: Law, mu: Fraction, bet: Bet, n: int) -> Fraction:
    """``E[K_n]`` by exhaustive enumeration (equals 1 under the null ``E Y = mu``)."""
    return sum((p * k for p, k in wealth_enumeration(law, mu, bet, n)), Fraction(0))


def prob_wealth_at_least(law: Law, mu: Fraction, bet: Bet, n: int, alpha: Fraction) -> Fraction:
    """Exact ``P(K_n >= 1/alpha)``."""
    if not (0 < alpha < 1):
        raise ValueError("alpha must lie in (0, 1)")
    return sum((p for p, k in wealth_enumeration(law, mu, bet, n) if k * alpha >= 1), Fraction(0))


def growth_proxy_moments(law: Law, mu: Fraction, lam: Fraction) -> tuple[Fraction, Fraction]:
    """``(g, v)`` with ``g = E Z`` and ``v = E (Z - g)**2`` for ``Z = u - u**2``, ``u = lam*(Y-mu)``."""
    check_law(law)
    z = [(p, lam * (y - mu) - (lam * (y - mu)) ** 2) for p, y in law]
    g = sum((p * zz for p, zz in z), Fraction(0))
    v = sum((p * (zz - g) ** 2 for p, zz in z), Fraction(0))
    return g, v


def check_bet_bound(law: Law, mu: Fraction, lam: Fraction) -> None:
    """Require ``|lam * (y - mu)| <= 1/2`` for every atom."""
    check_law(law)
    if any(abs(lam * (y - mu)) > Fraction(1, 2) for _, y in law):
        raise ValueError("bet too large: |lam * (y - mu)| must be at most 1/2")


def growth_rate_lower_bound(law: Law, mu: Fraction, lam: Fraction) -> Fraction:
    """Exact ``lam * delta - lam**2 * V`` with ``delta = E Y - mu``, ``V = E (Y - mu)**2``."""
    check_bet_bound(law, mu, lam)
    delta = law_mean(law) - mu
    second = sum((p * (y - mu) ** 2 for p, y in law), Fraction(0))
    return lam * delta - lam * lam * second


def expected_log_wealth_interval(law: Law, mu: Fraction, lam: Fraction, n: int):
    """Interval enclosure of ``E log K_n`` for the constant bet ``lam`` (enumeration)."""
    check_bet_bound(law, mu, lam)
    total = iv.mpf(0)
    for p, k in wealth_enumeration(law, mu, lambda _h: lam, n):
        total += (
            iv.mpf(p.numerator)
            / iv.mpf(p.denominator)
            * iv.log(iv.mpf(k.numerator) / iv.mpf(k.denominator))
        )
    return total


def chebyshev_failure_bound(law: Law, mu: Fraction, lam: Fraction, alpha: Fraction, n: int):
    """Interval for ``n*v / (n*g - log(1/alpha))**2``, or ``None`` if ``n*g <= log(1/alpha)``.

    Upper-bounds the probability that the wealth after ``n`` draws stays below ``1/alpha``.
    """
    check_bet_bound(law, mu, lam)
    if not (0 < alpha < 1):
        raise ValueError("alpha must lie in (0, 1)")
    g, v = growth_proxy_moments(law, mu, lam)
    log_inv_alpha = iv.log(iv.mpf(alpha.denominator) / iv.mpf(alpha.numerator))
    d = n * (iv.mpf(g.numerator) / iv.mpf(g.denominator)) - log_inv_alpha
    if d.a <= 0:
        return None
    return n * (iv.mpf(v.numerator) / iv.mpf(v.denominator)) / (d * d)


def min_samples_expected_log(alpha: Fraction, rate: Fraction) -> int:
    """Least ``n`` with ``n * rate >= log(1/alpha)``, certified by interval arithmetic."""
    if not (0 < alpha < 1) or rate <= 0:
        raise ValueError("require 0 < alpha < 1 and rate > 0")
    target = iv.log(iv.mpf(alpha.denominator) / iv.mpf(alpha.numerator))
    r = iv.mpf(rate.numerator) / iv.mpf(rate.denominator)
    n = max(1, int((target / r).b))
    while n > 1 and (n - 1) * r >= target and ((n - 1) * r - target).a > 0:
        n -= 1
    while not ((n * r - target).a >= 0):
        n += 1
    return n


def bonferroni_e_threshold(alpha: Fraction, peeks: int) -> Fraction:
    """The threshold ``M / alpha`` for ``M`` e-variables tested at familywise level ``alpha``."""
    if alpha <= 0 or alpha >= 1 or peeks < 1:
        raise ValueError("require 0 < alpha < 1 and peeks >= 1")
    return Fraction(peeks, 1) / alpha


def familywise_error(
    probs: Sequence[Fraction], evars: Sequence[Sequence[Fraction]], threshold: Fraction
) -> Fraction:
    """Exact ``P(exists j: e_j >= threshold)`` on a finite space.

    ``probs[w]`` is the probability of atom ``w`` and ``evars[j][w]`` the value of e-variable
    ``j`` there. Each e-variable must be nonnegative with expectation at most 1.
    """
    if sum(probs, Fraction(0)) != 1 or any(p < 0 for p in probs):
        raise ValueError("probs must be a probability vector")
    for e in evars:
        if len(e) != len(probs) or any(v < 0 for v in e):
            raise ValueError("e-variables must be nonnegative and match the space")
        if sum((p * v for p, v in zip(probs, e)), Fraction(0)) > 1:
            raise ValueError("an e-variable has expectation above 1")
    return sum(
        (p for w, p in enumerate(probs) if any(e[w] >= threshold for e in evars)), Fraction(0)
    )
