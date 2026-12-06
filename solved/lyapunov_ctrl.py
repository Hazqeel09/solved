"""Exact rational oracles for discrete Lyapunov contraction, ISS, LQR Riccati, and saturation."""

from __future__ import annotations

from fractions import Fraction


def lyapunov_geometric_envelope(v0: Fraction, alpha: Fraction, steps: int) -> Fraction:
    """Exact geometric Lyapunov upper bound (1 - alpha)^k * V(0)."""
    if v0 < 0 or not (0 < alpha < 1) or steps < 0:
        raise ValueError("require v0 >= 0, 0 < alpha < 1, steps >= 0")
    return ((1 - alpha) ** steps) * v0


def iss_tube_and_bound(
    v0: Fraction, rho: Fraction, gamma: Fraction, d_max: Fraction, steps: int
) -> tuple[Fraction, Fraction]:
    """Return (invariant tube radius R = gamma*d/(1-rho), step-k bound R + rho^k (v0 - R))."""
    if not (0 <= rho < 1) or gamma < 0 or d_max < 0 or steps < 0:
        raise ValueError("require 0 <= rho < 1, gamma >= 0, d_max >= 0, steps >= 0")
    radius = gamma * d_max / (1 - rho)
    bound = radius + (rho**steps) * (v0 - radius)
    return radius, bound


def lqr_bellman_step(
    a: Fraction,
    b: Fraction,
    q: Fraction,
    r: Fraction,
    p: Fraction,
    x: Fraction,
    u: Fraction,
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return (K*, p_next, exact Bellman cost, exact quadratic excess D*(u + K* x)^2)."""
    if q < 0 or r <= 0 or p < 0:
        raise ValueError("require q >= 0, r > 0, p >= 0")
    denom = r + b * b * p
    k_star = a * b * p / denom
    p_next = q + a * a * p * r / denom
    cost = q * x * x + r * u * u + p * (a * x + b * u) ** 2
    excess = denom * (u + k_star * x) ** 2
    return k_star, p_next, cost, excess


def saturation_escape_radius_and_bound(
    a: Fraction, u_max: Fraction, x0_abs: Fraction, steps: int
) -> tuple[Fraction, Fraction]:
    """Return (escape radius u_max/(a-1), lower bound R + a^k (|x0| - R)) for unstable a > 1."""
    if a <= 1 or u_max <= 0 or steps < 0:
        raise ValueError("require a > 1, u_max > 0, steps >= 0")
    radius = u_max / (a - 1)
    if x0_abs <= radius:
        raise ValueError("initial magnitude must strictly exceed escape radius u_max / (a - 1)")
    delta = x0_abs - radius
    return radius, radius + (a**steps) * delta


def deadzone_step(x: Fraction, eps: Fraction, eta: Fraction) -> tuple[Fraction, bool]:
    """Step inward by eta from x and report whether the result remains in [-eps, eps]."""
    if eps <= 0 or eta <= 0:
        raise ValueError("eps and eta must be positive")
    x_next = x - eta if x >= 0 else x + eta
    return x_next, abs(x_next) <= eps


def simulate_saturated_unstable(
    a: Fraction, u_max: Fraction, x0: Fraction, controls: list[Fraction]
) -> list[Fraction]:
    """Trajectory of x_{k+1} = a x_k + u_k for a > 1 under controls with |u_k| <= u_max."""
    if a <= 1 or u_max <= 0:
        raise ValueError("require a > 1 and u_max > 0")
    if any(abs(u) > u_max for u in controls):
        raise ValueError("control exceeds the saturation level")
    xs = [x0]
    for u in controls:
        xs.append(a * xs[-1] + u)
    return xs
