"""Exact discrete Renyi divergences and RDP composition / post-processing oracles.

For an integer order ``alpha >= 2`` the Renyi sum ``S_alpha(p||q) = sum_x p_x^alpha q_x^(1-alpha)``
is an exact ``Fraction`` computed straight from the probability mass functions, so composition,
post-processing and order monotonicity can be checked by exact arithmetic on explicit finite
mechanisms.  ``D_alpha = log(S_alpha) / (alpha - 1)`` is only ever compared through ``S``.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from fractions import Fraction

from mpmath import workdps

from .mpmath_scope import iv_workprec

Pmf = Sequence[Fraction]


def _check_pmf(p: Pmf, positive: bool = False) -> None:
    if any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("not a probability mass function")
    if positive and any(x <= 0 for x in p):
        raise ValueError("reference distribution needs full support")


def renyi_sum(alpha: int, p: Pmf, q: Pmf) -> Fraction:
    """Return ``sum_x p_x^alpha / q_x^(alpha-1)`` exactly (integer ``alpha >= 2``, ``q > 0``)."""
    if not isinstance(alpha, int) or alpha < 2:
        raise ValueError("exact oracle requires an integer order alpha >= 2")
    if len(p) != len(q):
        raise ValueError("p and q must have equal length")
    _check_pmf(p)
    _check_pmf(q, positive=True)
    return sum((a**alpha / b ** (alpha - 1) for a, b in zip(p, q, strict=True)), Fraction(0))


def renyi_divergence_float(alpha: int, p: Pmf, q: Pmf) -> float:
    """Return ``log(S_alpha)/(alpha-1)`` as a float (sanity value only; compare via ``S``)."""
    return math.log(float(renyi_sum(alpha, p, q))) / (alpha - 1)


@iv_workprec(120)
def leq_budget(alpha: int, s: Fraction, eps: Fraction) -> bool:
    """Decide ``log(s)/(alpha-1) <= eps`` exactly for rational ``eps = a/b``: ``s^b <= e^{a(alpha-1)}``.

    Uses an enclosure of ``e`` by rationals; returns ``True`` only when provably true, and
    raises if the comparison is too close to decide at the built-in precision.
    """
    if s <= 0:
        raise ValueError("s must be positive")
    num, den = eps.numerator, eps.denominator
    # compare log(s) * den <= num * (alpha - 1) using mpmath interval arithmetic
    from mpmath import iv

    lhs = iv.log(iv.mpf(s.numerator) / s.denominator) * den
    rhs = iv.mpf(num) * (alpha - 1)
    if lhs.b <= rhs.a:
        return True
    if lhs.a > rhs.b:
        return False
    raise ArithmeticError("comparison undecided at working precision")


def product_law(p1: Pmf, p2: Pmf) -> list[Fraction]:
    """Return the product mass function on pairs, in row-major order."""
    return [a * b for a in p1 for b in p2]


def iid_law(p: Pmf, n: int) -> list[Fraction]:
    """Return the law of ``n`` i.i.d. draws, enumerated over all ``len(p)**n`` tuples."""
    if n < 0:
        raise ValueError("n must be >= 0")
    out = []
    for tup in itertools.product(range(len(p)), repeat=n):
        w = Fraction(1)
        for i in tup:
            w *= p[i]
        out.append(w)
    return out


def adaptive_joint(p1: Pmf, p2: Sequence[Pmf]) -> list[Fraction]:
    """Joint law ``(x, y) -> p1[x] * p2[x][y]`` of an adaptively composed mechanism."""
    return [p1[x] * p2[x][y] for x in range(len(p1)) for y in range(len(p2[x]))]


def push_kernel(p: Pmf, kernel: Sequence[Pmf]) -> list[Fraction]:
    """Push ``p`` through a Markov kernel (row ``x`` is the law of the output given ``x``)."""
    if len(kernel) != len(p):
        raise ValueError("kernel needs one row per input")
    for row in kernel:
        _check_pmf(row)
    width = len(kernel[0])
    if any(len(r) != width for r in kernel):
        raise ValueError("kernel rows must have equal length")
    return [sum((p[x] * kernel[x][y] for x in range(len(p))), Fraction(0)) for y in range(width)]


def gaussian_rdp(alpha: Fraction, sensitivity: Fraction, sigma: Fraction) -> Fraction:
    """Return ``alpha * Delta^2 / (2 sigma^2)``, the Renyi divergence of ``N(mu, s^2)`` shifted by
    ``Delta`` (proved for ``alpha > 1`` in Lean as ``gaussian_rdp_exact``)."""
    if alpha <= 1 or sensitivity <= 0 or sigma <= 0:
        raise ValueError("require alpha > 1, sensitivity > 0, sigma > 0")
    return alpha * sensitivity * sensitivity / (Fraction(2, 1) * sigma * sigma)


@workdps(30)
def gaussian_renyi_numeric(alpha: float, mu1: float, mu2: float, var: float) -> float:
    """Return ``log(int p1 (p1/p2)^(alpha-1) dx)/(alpha-1)`` by numerical quadrature (mpmath).

    Independent of the closed form: a numerical-integration sanity oracle, not a certificate.
    """
    from mpmath import exp, inf, log, mpf, pi, quad, sqrt

    if alpha <= 1 or var <= 0:
        raise ValueError("require alpha > 1 and var > 0")
    a, m1, m2, v = mpf(alpha), mpf(mu1), mpf(mu2), mpf(var)

    def pdf(m, x):
        return exp(-((x - m) ** 2) / (2 * v)) / sqrt(2 * pi * v)

    def integrand(x):
        return pdf(m1, x) * (pdf(m1, x) / pdf(m2, x)) ** (a - 1)

    pts = [-inf, min(m1, m2) - 5 * sqrt(v), max(m1, m2) + 5 * sqrt(v), inf]
    return float(log(quad(integrand, pts)) / (a - 1))


def optimal_rdp_to_dp(quad_coeff_b: float, delta: float) -> tuple[float, float]:
    """Return ``(alpha*, eps*)`` minimizing ``alpha*B + ln(1/delta)/(alpha-1)`` over ``alpha > 1``."""
    if quad_coeff_b <= 0.0 or not (0.0 < delta < 1.0):
        raise ValueError("require quad_coeff_b > 0 and delta in (0, 1)")
    log_inv_d = math.log(1.0 / delta)
    a_star = 1.0 + math.sqrt(log_inv_d / quad_coeff_b)
    eps_star = quad_coeff_b + 2.0 * math.sqrt(quad_coeff_b * log_inv_d)
    return a_star, eps_star


def min_noise_variance_for_rdp(
    steps_t: Fraction, alpha: Fraction, sensitivity: Fraction, target_eps: Fraction
) -> Fraction:
    """Return the variance floor ``T * alpha * Delta^2 / (2 * eps)``."""
    if steps_t <= 0 or alpha <= 1 or sensitivity <= 0 or target_eps <= 0:
        raise ValueError("invalid RDP parameters")
    return steps_t * alpha * sensitivity * sensitivity / (Fraction(2, 1) * target_eps)


def randomized_response(eps_prob: Fraction) -> list[Pmf]:
    """Return the two output laws of binary randomized response keeping the bit w.p. ``1-eps_prob``."""
    if not (0 < eps_prob < 1):
        raise ValueError("eps_prob must lie in (0, 1)")
    return [[1 - eps_prob, eps_prob], [eps_prob, 1 - eps_prob]]
