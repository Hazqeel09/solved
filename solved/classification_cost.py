"""Adaptive and cohort-level measurement complexity for threshold screening.

Companion to ``results/cohort-classification-cost/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Stats/ThresholdScreening.lean``.

Under Gaussian observation noise with standard deviation ``sigma`` and margin
``|mu_i - tau| >= gap / 2`` (so nearest above- and below-threshold hypotheses are
separated by ``gap``, and shifting an arm across the threshold ``tau`` has Gaussian
KL divergence ``gap^2 / (8 * sigma^2)``):

1. Any adaptive sequential protocol with per-arm error ``<= delta`` (``0 < delta < 1/2``)
   spends at least ``(8 * sigma^2 / gap^2) * sym_kl(delta)`` expected draws per arm.
2. Any product-separable (independent-arm) protocol achieving simultaneous FWER ``<= delta``
   across ``N`` arms spends at least ``N * (8 * sigma^2 / gap^2) * sym_kl(eps*(N, delta))``
   total draws, where ``eps*(N, delta) = 1 - (1 - delta)^(1/N)``.
3. Equal allocation with ``n = (8 * sigma^2 / gap^2) * ln(N / delta)`` draws per arm
   achieves simultaneous FWER ``<= delta`` via the one-sided sub-Gaussian Chernoff bound.
"""

from __future__ import annotations

import math


def _positive(name: str, value: float) -> float:
    x = float(value)
    if x <= 0.0:
        raise ValueError(f"{name} must be positive, got {value}")
    return x


def _check_cohort(n_designs: int, delta: float) -> tuple[int, float]:
    n = int(n_designs)
    if n < 1:
        raise ValueError(f"n_designs must be at least 1, got {n}")
    d = float(delta)
    if not 0.0 < d < 0.5:
        raise ValueError(f"delta must lie in (0, 1/2), got {d}")
    return n, d


def sym_kl(eps: float) -> float:
    """Symmetric binary KL ``(1 - 2 * eps) * ln((1 - eps) / eps)`` for ``eps in (0, 1/2]``."""
    e = float(eps)
    if not 0.0 < e <= 0.5:
        raise ValueError(f"eps must lie in (0, 1/2], got {eps}")
    return (1.0 - 2.0 * e) * math.log((1.0 - e) / e)


def boundary_error_rate(n_designs: int, delta: float) -> float:
    """Equalized per-arm error rate ``eps*(N, delta) = 1 - (1 - delta)^(1/N)``."""
    n, d = _check_cohort(n_designs, delta)
    # Use expm1/log1p for numerical stability at large N or small delta.
    return -math.expm1(math.log1p(-d) / n)


def per_design_necessary(sigma: float, gap: float, delta_i: float) -> float:
    """Adaptive per-arm expected-draw lower bound ``(8 * sigma^2 / gap^2) * sym_kl(delta_i)``.

    Corresponds to shifting a design at margin ``gap / 2`` across the threshold ``tau``
    (boundary KL divergence ``gap^2 / (8 * sigma^2)``).
    """
    s = _positive("sigma", sigma)
    g = _positive("gap", gap)
    d = float(delta_i)
    if not 0.0 < d < 0.5:
        raise ValueError(f"delta_i must lie in (0, 1/2), got {d}")
    return 8.0 * s * s / (g * g) * sym_kl(d)


def adaptive_cohort_lower(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    """Unconditional adaptive lower bound ``N * (8 * sigma^2 / gap^2) * sym_kl(delta)``.

    Holds for EVERY adaptive protocol (even with correlated stopping) achieving error
    at most ``delta`` on every arm, without any independence assumption.
    """
    n, d = _check_cohort(n_designs, delta)
    return n * per_design_necessary(sigma, gap, d)


def necessary_measurements(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    """Theorem 3: product-separable simultaneous-FWER lower bound on total measurements."""
    n, d = _check_cohort(n_designs, delta)
    eps_star = boundary_error_rate(n, d)
    return n * per_design_necessary(sigma, gap, eps_star)


def sufficient_measurements(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    """Theorem 4a: total measurements used by the equal-allocation threshold rule."""
    n, d = _check_cohort(n_designs, delta)
    s = _positive("sigma", sigma)
    g = _positive("gap", gap)
    return 8.0 * n * s * s / (g * g) * math.log(n / d)


def per_design_sufficient(n_designs: int, sigma: float, gap: float, delta: float) -> float:
    """Per-design measurement count ``(8 * sigma^2 / gap^2) * ln(N / delta)``."""
    return sufficient_measurements(n_designs, sigma, gap, delta) / int(n_designs)


def bound_ratio(n_designs: int, delta: float) -> float:
    """Exact ratio ``sufficient / product-separable necessary = ln(N / delta) / sym_kl(eps*)``."""
    n, d = _check_cohort(n_designs, delta)
    eps_star = boundary_error_rate(n, d)
    return math.log(n / d) / sym_kl(eps_star)
