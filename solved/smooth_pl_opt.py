"""Exact rational runs of gradient descent and Nesterov's method on diagonal quadratics.

``f(x) = (1/2) sum_i lam_i x_i^2`` has gradient ``lam_i x_i``, smoothness constant
``L = max lam``, strong-convexity (and Polyak-Lojasiewicz) constant ``mu = min lam`` and minimum
value ``0`` at the origin.  All iterates are ``Fraction`` vectors, so the inequalities used in the
proofs (descent lemma, PL contraction, Nesterov's Lyapunov decrease) can be checked exactly.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

Vec = list[Fraction]


def _check_spectrum(lams: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    if len(lams) == 0 or any(lam <= 0 for lam in lams):
        raise ValueError("eigenvalues must be a nonempty list of positive numbers")
    return min(lams), max(lams)


def quad_value(lams: Sequence[Fraction], x: Sequence[Fraction]) -> Fraction:
    """Return ``f(x) = (1/2) sum lam_i x_i^2``."""
    if len(lams) != len(x):
        raise ValueError("lams and x must have equal length")
    return sum((lam * xi * xi for lam, xi in zip(lams, x)), Fraction(0)) / 2


def quad_grad(lams: Sequence[Fraction], x: Sequence[Fraction]) -> Vec:
    """Return the gradient ``(lam_i x_i)``."""
    if len(lams) != len(x):
        raise ValueError("lams and x must have equal length")
    return [lam * xi for lam, xi in zip(lams, x)]


def sq_norm(x: Sequence[Fraction]) -> Fraction:
    """Return ``sum x_i^2``."""
    return sum((xi * xi for xi in x), Fraction(0))


def gd_run(
    lams: Sequence[Fraction], x0: Sequence[Fraction], step: Fraction, iters: int
) -> list[Vec]:
    """Return the iterates ``x_0, ..., x_iters`` of ``x <- x - step * grad f(x)``."""
    _check_spectrum(lams)
    if iters < 0:
        raise ValueError("iters must be nonnegative")
    xs = [list(x0)]
    for _ in range(iters):
        g = quad_grad(lams, xs[-1])
        xs.append([xi - step * gi for xi, gi in zip(xs[-1], g)])
    return xs


def descent_decrease(lams: Sequence[Fraction], x: Sequence[Fraction], step: Fraction) -> Fraction:
    """Return ``f(x) - f(x - step grad f(x))``."""
    g = quad_grad(lams, x)
    xn = [xi - step * gi for xi, gi in zip(x, g)]
    return quad_value(lams, x) - quad_value(lams, xn)


def descent_lemma_guarantee(
    lams: Sequence[Fraction], x: Sequence[Fraction], step: Fraction
) -> Fraction:
    """Return the guaranteed decrease ``(step - (L/2) step^2) ||grad f(x)||^2``."""
    _, big_l = _check_spectrum(lams)
    return (step - big_l / 2 * step * step) * sq_norm(quad_grad(lams, x))


def exact_sqrt(q: Fraction) -> Fraction:
    """Return the rational square root of ``q``; raise ``ValueError`` if it is irrational."""
    if q < 0:
        raise ValueError("negative argument")
    n, d = q.numerator, q.denominator
    rn, rd = math.isqrt(n), math.isqrt(d)
    if rn * rn != n or rd * rd != d:
        raise ValueError("square root is irrational")
    return Fraction(rn, rd)


def nesterov_run(
    lams: Sequence[Fraction], x0: Sequence[Fraction], iters: int
) -> tuple[list[Vec], list[Vec]]:
    """Run Nesterov's constant-momentum scheme with ``tau = sqrt(mu/L)`` (must be rational).

    ``y_k = (x_k + tau v_k)/(1 + tau)``, ``x_{k+1} = y_k - grad f(y_k)/L``,
    ``v_{k+1} = (1 - tau) v_k + tau y_k - (tau/mu) grad f(y_k)``, ``v_0 = x_0``.
    Returns the lists ``(x_0..x_iters, v_0..v_iters)``.
    """
    mu, big_l = _check_spectrum(lams)
    if iters < 0:
        raise ValueError("iters must be nonnegative")
    tau = exact_sqrt(mu / big_l)
    xs, vs = [list(x0)], [list(x0)]
    for _ in range(iters):
        x, v = xs[-1], vs[-1]
        y = [(xi + tau * vi) / (1 + tau) for xi, vi in zip(x, v)]
        g = quad_grad(lams, y)
        xs.append([yi - gi / big_l for yi, gi in zip(y, g)])
        vs.append([(1 - tau) * vi + tau * yi - (tau / mu) * gi for vi, yi, gi in zip(v, y, g)])
    return xs, vs


def nesterov_lyapunov(
    lams: Sequence[Fraction], x: Sequence[Fraction], v: Sequence[Fraction]
) -> Fraction:
    """Return ``Phi = f(x) - f(0) + (mu/2) ||v||^2`` (minimizer ``0``)."""
    mu, _ = _check_spectrum(lams)
    return quad_value(lams, x) + mu / 2 * sq_norm(v)


def pl_holds(lams: Sequence[Fraction], x: Sequence[Fraction]) -> bool:
    """Check ``||grad f(x)||^2 >= 2 mu (f(x) - 0)`` exactly at ``x``."""
    mu, _ = _check_spectrum(lams)
    return sq_norm(quad_grad(lams, x)) >= 2 * mu * quad_value(lams, x)


def step_amplification(big_l: Fraction, eta: Fraction) -> Fraction:
    """Return ``|1 - eta L|``, the per-step factor of gradient descent on ``(L/2) x^2``."""
    if big_l <= 0:
        raise ValueError("L must be positive")
    return abs(1 - eta * big_l)


def smooth_descent_factor(lip_l: Fraction, step_eta: Fraction) -> tuple[Fraction, Fraction]:
    """Return ``(eta - (L/2) eta^2, 1/(2L))``; the first never exceeds the second."""
    if lip_l <= 0:
        raise ValueError("lip_l must be positive")
    return step_eta - lip_l / 2 * step_eta * step_eta, 1 / (2 * lip_l)


def iterations_for_accuracy(kappa: Fraction, eps: Fraction) -> int:
    """Smallest integer ``k`` with ``exp(-k/kappa) <= eps`` (``k >= kappa ln(1/eps)``).

    Computed as ``ceil(kappa * log(1/eps))`` with ``math.log``; this is a
    floating-point helper, not a certificate.
    """
    if kappa <= 0 or not (0 < eps < 1):
        raise ValueError("require kappa > 0 and 0 < eps < 1")
    k = max(0, math.ceil(float(kappa) * math.log(1 / float(eps))))
    return k
