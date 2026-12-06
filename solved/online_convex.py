"""Exact-rational online gradient descent runs and bound oracles.

Vectors are tuples of ``Fraction``.  The helpers run projected OGD on explicit rational losses
so that regret bounds can be checked by exact arithmetic against the actual loss sequence.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Sequence
from fractions import Fraction

Vec = tuple[Fraction, ...]


def vsub(a: Vec, b: Vec) -> Vec:
    """Return ``a - b``."""
    return tuple(x - y for x, y in zip(a, b, strict=True))


def vscale(c: Fraction, a: Vec) -> Vec:
    """Return ``c * a``."""
    return tuple(c * x for x in a)


def dot(a: Vec, b: Vec) -> Fraction:
    """Return the Euclidean inner product."""
    return sum((x * y for x, y in zip(a, b, strict=True)), Fraction(0))


def sqnorm(a: Vec) -> Fraction:
    """Return the squared Euclidean norm."""
    return dot(a, a)


def clip_box(a: Vec, radius: Fraction) -> Vec:
    """Euclidean projection onto the box ``[-radius, radius]^k`` (coordinatewise clipping)."""
    if radius < 0:
        raise ValueError("radius must be >= 0")
    return tuple(max(-radius, min(radius, x)) for x in a)


def ogd_run(
    grad: Callable[[int, Vec], Vec],
    x0: Vec,
    etas: Sequence[Fraction],
    radius: Fraction | None = None,
) -> tuple[list[Vec], list[Vec]]:
    """Run OGD ``x_{t+1} = Proj(x_t - eta_t g_t)``, ``g_t = grad(t, x_t)``.

    ``radius=None`` means no projection.  Returns the iterates ``x_0..x_T`` and gradients
    ``g_0..g_{T-1}`` where ``T = len(etas)``.  The start point must lie in the box.
    """
    if any(e <= 0 for e in etas):
        raise ValueError("step sizes must be positive")
    if radius is not None and any(abs(c) > radius for c in x0):
        raise ValueError("x0 must lie in the box")
    xs = [x0]
    gs: list[Vec] = []
    for t, eta in enumerate(etas):
        g = grad(t, xs[-1])
        gs.append(g)
        nxt = vsub(xs[-1], vscale(eta, g))
        xs.append(clip_box(nxt, radius) if radius is not None else nxt)
    return xs, gs


def regret(
    loss: Callable[[int, Vec], Fraction], xs: Sequence[Vec], u: Vec, horizon: int
) -> Fraction:
    """Return ``sum_{t<horizon} (loss(t, x_t) - loss(t, u))``."""
    return sum((loss(t, xs[t]) - loss(t, u) for t in range(horizon)), Fraction(0))


def harmonic_number(n: int) -> Fraction:
    """Return the exact harmonic number ``H_n = sum_{i=1}^n 1/i``."""
    if n < 0:
        raise ValueError("n must be >= 0")
    return sum((Fraction(1, i) for i in range(1, n + 1)), Fraction(0))


def strongly_convex_regret_ceiling(sq_grad_norms: Sequence[Fraction], mu: Fraction) -> Fraction:
    """Return ``sum_t ||g_t||^2 / (2 mu (t+1))``, the exact ceiling of the HAK regret bound."""
    if mu <= 0:
        raise ValueError("mu must be positive")
    return sum((s / (2 * mu * (t + 1)) for t, s in enumerate(sq_grad_norms)), Fraction(0))


def ogd_ceiling(
    x0_sub_u_sq: Fraction, eta: Fraction, sq_grad_norms: Sequence[Fraction]
) -> Fraction:
    """Return ``||x_0-u||^2/(2 eta) + (eta/2) sum ||g_t||^2``, the constant-step OGD ceiling."""
    if eta <= 0:
        raise ValueError("eta must be positive")
    return x0_sub_u_sq / (2 * eta) + eta / 2 * sum(sq_grad_norms, Fraction(0))


def ogd_optimal_bound(diameter_d: float, grad_g: float, horizon_t: int) -> tuple[float, float]:
    """Return ``(eta_star, D G sqrt(T))`` with ``eta_star = D / (G sqrt(T))`` (float sanity value)."""
    if diameter_d <= 0.0 or grad_g <= 0.0 or horizon_t < 1:
        raise ValueError("require positive D, G and horizon_t >= 1")
    st = math.sqrt(float(horizon_t))
    return diameter_d / (grad_g * st), diameter_d * grad_g * st


def adagrad_telescoping_sum(sq_grads: Sequence[float], init_s0: float = 0.0) -> tuple[float, float]:
    """Return ``(sum a_k / sqrt(S_{k+1}), 2 (sqrt(S_T) - sqrt(S_0)))`` (float sanity values)."""
    if not sq_grads or init_s0 < 0.0 or any(a < 0.0 for a in sq_grads):
        raise ValueError("nonempty nonnegative sq_grads and init_s0 >= 0 required")
    s = init_s0
    total = 0.0
    for a in sq_grads:
        s += a
        if s <= 0.0:
            raise ValueError("partial sums S_{k+1} must be positive")
        total += a / math.sqrt(s)
    return total, 2.0 * (math.sqrt(s) - math.sqrt(init_s0))
