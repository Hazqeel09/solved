"""Exact Free-Energy Perturbation, Bennett Acceptance Ratio, Jarzynski bias, and alchemical staging.

Companion to ``results/jarzynski-fep-barriers/PROOF.md`` and the Lean 4 / Mathlib formalization in
``formal/Formal/Physics/JarzynskiBounds.lean``.

Exact ``fractions.Fraction`` arithmetic is used for Bennett harmonic overlap ``O_BAR(p, q)``,
bridge variance factors, optimal Bennett bridge weights, and total variation / χ² divergences.
Numerically stable transcendental routines compute Boltzmann ensembles, Helmholtz free energies,
the unique BAR root via bisection, exact finite-N Jarzynski bias via exhaustive i.i.d. enumeration
on small state spaces, and multi-window alchemical staging KL profiles.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from fractions import Fraction


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def _validate_pos_pmf(
    name: str,
    probs: Sequence[Fraction | int | float | str],
) -> list[Fraction]:
    if not probs:
        raise ValueError(f"{name} must be non-empty")
    out = [_to_fraction(name, v) for v in probs]
    if any(p <= 0 for p in out):
        raise ValueError(f"all entries of {name} must be strictly positive")
    if sum(out, Fraction(0)) != 1:
        raise ValueError(f"{name} must sum to 1, got {sum(out, Fraction(0))}")
    return out


# ---------------------------------------------------------------------------
# Exact rational Bennett overlap, bridge variance, and χ² comparison
# ---------------------------------------------------------------------------


def exact_bar_overlap(
    p: Sequence[Fraction | int | float | str],
    q: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact Bennett harmonic overlap ``O_BAR(p, q) = sum_x 2 p(x) q(x) / (p(x) + q(x))``."""
    pf = _validate_pos_pmf("p", p)
    qf = _validate_pos_pmf("q", q)
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    return sum((2 * pi * qi / (pi + qi) for pi, qi in zip(pf, qf)), Fraction(0))


def exact_bar_variance_factor(
    p: Sequence[Fraction | int | float | str],
    q: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact optimal BAR per-sample variance factor ``2 / O_BAR(p, q) - 2``."""
    return Fraction(2) / exact_bar_overlap(p, q) - 2


def exact_bridge_variance_factor(
    p: Sequence[Fraction | int | float | str],
    q: Sequence[Fraction | int | float | str],
    weights: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact variance factor ``(sum w^2 q(p+q)/p) / (sum w q)^2 - 2`` for positive bridge ``w``."""
    pf = _validate_pos_pmf("p", p)
    qf = _validate_pos_pmf("q", q)
    if len(pf) != len(qf) or len(weights) != len(pf):
        raise ValueError("p, q, and weights must have equal length")
    wf = [_to_fraction("weights", v) for v in weights]
    if any(w <= 0 for w in wf):
        raise ValueError("all bridge weights must be strictly positive")
    num = sum((wi * wi * (qi * (pi + qi) / pi) for wi, pi, qi in zip(wf, pf, qf)), Fraction(0))
    den = sum((wi * qi for wi, qi in zip(wf, qf)), Fraction(0))
    return num / (den * den) - 2


def exact_bar_optimal_weights(
    p: Sequence[Fraction | int | float | str],
    q: Sequence[Fraction | int | float | str],
) -> list[Fraction]:
    """Exact Bennett optimal bridge weights ``w_BAR(x) = p(x) / (p(x) + q(x))``."""
    pf = _validate_pos_pmf("p", p)
    qf = _validate_pos_pmf("q", q)
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    return [pi / (pi + qi) for pi, qi in zip(pf, qf)]


def exact_chi2(
    q: Sequence[Fraction | int | float | str],
    p: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact Pearson ``χ²(q ‖ p)``."""
    pf = _validate_pos_pmf("p", p)
    qf = _validate_pos_pmf("q", q)
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    return sum((pi * (qi / pi - 1) ** 2 for qi, pi in zip(qf, pf)), Fraction(0))


def exact_tv(
    p: Sequence[Fraction | int | float | str],
    q: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact total variation distance ``TV(p, q) = (1/2) sum_x |p(x) - q(x)|``."""
    pf = _validate_pos_pmf("p", p)
    qf = _validate_pos_pmf("q", q)
    if len(pf) != len(qf):
        raise ValueError("p and q must have equal length")
    return sum((abs(pi - qi) for pi, qi in zip(pf, qf)), Fraction(0)) / 2


# ---------------------------------------------------------------------------
# Boltzmann ensembles, BAR solver, exact finite-N Jarzynski bias, and staging
# ---------------------------------------------------------------------------


def boltzmann_ensemble(beta: float, energies: Sequence[float]) -> tuple[list[float], float]:
    """Return ``(P, F)`` where ``P(x) ∝ e^{-β U(x)}`` and ``F = -β⁻¹ ln Z``."""
    b = float(beta)
    if b <= 0.0:
        raise ValueError(f"beta must be > 0, got {b}")
    if not energies:
        raise ValueError("energies must be non-empty")
    us = [float(u) for u in energies]
    shift = max(-b * u for u in us)
    unnorm = [math.exp(-b * u - shift) for u in us]
    z_shifted = sum(unnorm)
    probs = [w / z_shifted for w in unnorm]
    free_energy = -(shift + math.log(z_shifted)) / b
    return probs, free_energy


def fermi(u: float) -> float:
    """Numerically stable Fermi function ``f(u) = (1 + e^u)^{-1}``."""
    if u >= 0.0:
        e = math.exp(-u)
        return e / (1.0 + e)
    return 1.0 / (1.0 + math.exp(u))


def bar_residual(
    beta: float,
    p0: Sequence[float],
    p1: Sequence[float],
    delta_u: Sequence[float],
    c_guess: float,
) -> float:
    """Exact BAR residual ``E_{P0}[f(β(ΔU - C))] - E_{P1}[f(β(C - ΔU))]``."""
    e0 = sum(pi * fermi(beta * (du - c_guess)) for pi, du in zip(p0, delta_u))
    e1 = sum(pi * fermi(beta * (c_guess - du)) for pi, du in zip(p1, delta_u))
    return e0 - e1


def solve_bar_free_energy(
    beta: float,
    p0: Sequence[float],
    p1: Sequence[float],
    delta_u: Sequence[float],
    *,
    tol: float = 1e-13,
) -> float:
    """Find the unique root ``C = ΔF`` of the strictly increasing BAR residual via bisection."""
    if beta <= 0.0:
        raise ValueError(f"beta must be > 0, got {beta}")
    lo = min(delta_u) - 1.0
    hi = max(delta_u) + 1.0
    while bar_residual(beta, p0, p1, delta_u, lo) > 0.0:
        lo -= max(1.0, hi - lo)
    while bar_residual(beta, p0, p1, delta_u, hi) < 0.0:
        hi += max(1.0, hi - lo)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if bar_residual(beta, p0, p1, delta_u, mid) < 0.0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= tol * max(1.0, abs(mid)):
            break
    return 0.5 * (lo + hi)


def exact_jarzynski_bias_enumeration(
    n_samples: int,
    p0: Sequence[float],
    weights: Sequence[float],
) -> float:
    """Exact ``N``-sample Jarzynski bias ``-E_{P0^{⊗ N}}[ln((1/N) sum_{i=1}^N Y_i)]`` on small spaces.

    Enumerates all ``|X|^N`` i.i.d. tuples; intended for exact small-space verification.
    """
    if n_samples < 1:
        raise ValueError(f"n_samples must be >= 1, got {n_samples}")
    if len(p0) != len(weights) or not p0:
        raise ValueError("p0 and weights must be non-empty sequences of equal length")
    if any(w <= 0.0 for w in weights):
        raise ValueError("all weights must be strictly positive")
    k = len(p0)
    total = 0.0
    for idx_tuple in itertools.product(range(k), repeat=n_samples):
        prob = 1.0
        avg_y = 0.0
        for idx in idx_tuple:
            prob *= p0[idx]
            avg_y += weights[idx]
        avg_y /= n_samples
        total += prob * math.log(avg_y)
    return -total


def alchemical_window_kls(
    beta: float,
    u0: Sequence[float],
    u1: Sequence[float],
    n_windows: int,
) -> tuple[list[float], float]:
    """Return ``([KL(P_{λ_{k+1}} ‖ P_{λ_k})], total_KL)`` for ``M`` equal linear λ-windows."""
    if beta <= 0.0:
        raise ValueError(f"beta must be > 0, got {beta}")
    if n_windows < 1:
        raise ValueError(f"n_windows must be >= 1, got {n_windows}")
    if len(u0) != len(u1) or not u0:
        raise ValueError("u0 and u1 must be non-empty sequences of equal length")
    du = [b - a for a, b in zip(u0, u1)]
    kls = []
    for k in range(n_windows):
        l1 = k / n_windows
        l2 = (k + 1) / n_windows
        p1, _ = boltzmann_ensemble(beta, [a + l1 * d for a, d in zip(u0, du)])
        p2, _ = boltzmann_ensemble(beta, [a + l2 * d for a, d in zip(u0, du)])
        kl = sum(q * math.log(q / p) for q, p in zip(p2, p1))
        kls.append(kl)
    return kls, sum(kls)
