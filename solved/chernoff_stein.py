"""Exact and interval oracles for Neyman-Pearson, Chernoff bounds and a finite-n Stein converse.

References: Neyman and Pearson (1933); Chernoff (1952); Cover and Thomas, Elements of Information
Theory, 2nd ed., Sections 11.7-11.9. The asymptotic Chernoff-Stein exponent is not computed here;
only finite-n inequalities and a labelled numerical illustration (in the tests) are used.
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction
from typing import Sequence

from mpmath import iv

Dist = Sequence[Fraction]


def _check_dist(p: Dist) -> None:
    if not p or any(x < 0 for x in p) or sum(p, Fraction(0)) != 1:
        raise ValueError("distribution must be nonempty, nonnegative, and sum to 1")


def _check_pair(p: Dist, q: Dist) -> None:
    _check_dist(p)
    _check_dist(q)
    if len(p) != len(q):
        raise ValueError("distributions must have equal length")


def min_type2_error(
    p: Dist, q: Dist, max_type1: Fraction
) -> tuple[list[Fraction], Fraction, Fraction]:
    """Neyman-Pearson test: minimise the q-acceptance b = sum phi q subject to p-acceptance
    a = sum phi p >= 1 - max_type1, where phi in [0,1] is the probability of accepting "p".

    Returns (phi, a, b). Greedy by decreasing likelihood ratio p/q (atoms with q = 0 first).
    """
    _check_pair(p, q)
    if not (0 <= max_type1 <= 1):
        raise ValueError("max_type1 must lie in [0, 1]")
    need = 1 - max_type1
    order = sorted(
        (i for i in range(len(p)) if p[i] > 0),
        key=lambda i: (q[i] != 0, q[i] / p[i]),
    )
    phi = [Fraction(0)] * len(p)
    a = Fraction(0)
    for i in order:
        if a >= need:
            break
        take = min(Fraction(1), (need - a) / p[i])
        phi[i] = take
        a += take * p[i]
    b = sum((phi[i] * q[i] for i in range(len(p))), Fraction(0))
    return phi, a, b


def chernoff_coefficient_interval(p: Dist, q: Dist, t: Fraction):
    """Return a rigorous mpmath interval containing sum_x p_x^t q_x^(1-t), t in (0, 1)."""
    _check_pair(p, q)
    if not (0 < t < 1):
        raise ValueError("t must lie in (0, 1)")
    total = iv.mpf(0)
    tt = iv.mpf(t.numerator) / iv.mpf(t.denominator)
    for px, qx in zip(p, q):
        if px == 0 or qx == 0:
            continue
        pi = iv.mpf(px.numerator) / iv.mpf(px.denominator)
        qi = iv.mpf(qx.numerator) / iv.mpf(qx.denominator)
        total += pi**tt * qi ** (1 - tt)
    return total


def overlap(p: Dist, q: Dist) -> Fraction:
    """Return the exact overlap sum_x min(p_x, q_x)."""
    _check_pair(p, q)
    return sum((min(a, b) for a, b in zip(p, q)), Fraction(0))


def total_error_iid(p: Dist, q: Dist, length: int) -> Fraction:
    """Return sum over all length-L sequences of min(P^L(x), Q^L(x)) by exact enumeration."""
    _check_pair(p, q)
    if length < 0:
        raise ValueError("length must be nonnegative")
    total = Fraction(0)
    for seq in itertools.product(range(len(p)), repeat=length):
        pw = Fraction(1)
        qw = Fraction(1)
        for s in seq:
            pw *= p[s]
            qw *= q[s]
        total += min(pw, qw)
    return total


def length_threshold(chernoff_exp: float, target_eps: float) -> float:
    """Return ln(1/eps) / C, the threshold for exp(-L C) <= eps (float)."""
    if chernoff_exp <= 0.0 or not (0.0 < target_eps < 1.0):
        raise ValueError("require chernoff_exp > 0 and target_eps in (0, 1)")
    return math.log(1.0 / target_eps) / chernoff_exp


def multiclass_union_bound(exponents: Sequence[float], length: float) -> tuple[float, float]:
    """Return (sum_j exp(-L C_j), M exp(-L min_j C_j)); the first is at most the second."""
    if not exponents or length < 0.0 or any(c <= 0.0 for c in exponents):
        raise ValueError("positive exponents and nonnegative length required")
    exact_sum = sum(math.exp(-length * c) for c in exponents)
    ceil = len(exponents) * math.exp(-length * min(exponents))
    return exact_sum, ceil


def kl_interval(p: Dist, q: Dist):
    """Return a rigorous interval for KL(p || q) = sum p log(p/q); needs q > 0 where p > 0."""
    _check_pair(p, q)
    total = iv.mpf(0)
    for px, qx in zip(p, q):
        if px == 0:
            continue
        if qx == 0:
            raise ValueError("KL is infinite: q vanishes where p is positive")
        ratio = iv.mpf(px.numerator) * iv.mpf(qx.denominator)
        ratio = ratio / (iv.mpf(px.denominator) * iv.mpf(qx.numerator))
        total += (iv.mpf(px.numerator) / iv.mpf(px.denominator)) * iv.log(ratio)
    return total


def stein_type2_lower_bound(n: int, kl, max_type1: Fraction):
    """Interval for exp(-(n KL + log 2) / (1 - eps)), the finite-n lower bound on type-II error
    of any test accepting p^n with probability at least 1 - eps (eps < 1)."""
    if n < 0 or not (0 <= max_type1 < 1):
        raise ValueError("require n >= 0 and max_type1 in [0, 1)")
    eps = iv.mpf(max_type1.numerator) / iv.mpf(max_type1.denominator)
    return iv.exp(-(n * kl + iv.log(2)) / (1 - eps))


def iid_law(dist: Dist, n: int) -> list[Fraction]:
    """Return the law of n iid draws, as a flat list indexed by itertools.product order."""
    _check_dist(dist)
    if n < 0:
        raise ValueError("n must be nonnegative")
    out = []
    for seq in itertools.product(range(len(dist)), repeat=n):
        w = Fraction(1)
        for s in seq:
            w *= dist[s]
        out.append(w)
    return out


def binomial_count_laws(p: Fraction, q: Fraction, n: int) -> tuple[list[Fraction], list[Fraction]]:
    """Laws of the success count of n iid Bernoulli(p) and Bernoulli(q) draws (a sufficient
    statistic for the likelihood ratio), as exact rationals."""
    if not (0 < p < 1 and 0 < q < 1) or n < 1:
        raise ValueError("require p, q in (0, 1) and n >= 1")
    pk = [math.comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(n + 1)]
    qk = [math.comb(n, k) * q**k * (1 - q) ** (n - k) for k in range(n + 1)]
    return pk, qk
