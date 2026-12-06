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


# ---------------------------------------------------------------------------
# Equal-budget comparison (negative result for "BAR dominates FEP")
# ---------------------------------------------------------------------------


def equal_budget_variance_factors(
    p: Sequence[Fraction | int | float | str],
    q: Sequence[Fraction | int | float | str],
) -> dict[str, Fraction]:
    """Delta-method variance factors (times total budget ``N``) of ``ln`` partition ratio.

    BAR with ``N/2`` samples from each ensemble: ``2 (2/O_BAR - 2)``.
    FEP with all ``N`` samples from ``p``: ``chi2(q || p)``; from ``q``: ``chi2(p || q)``.
    The per-ensemble comparison of ``bar_overlap_chi2_sandwich`` (BAR with ``n`` samples from each
    of two ensembles vs FEP with ``n``) is ``(2/O_BAR - 2)`` vs ``chi2``, i.e. a ``2n`` vs ``n``
    comparison; at equal total budget the BAR factor doubles.
    """
    return {
        "bar": 2 * exact_bar_variance_factor(p, q),
        "fep_from_p": exact_chi2(q, p),
        "fep_from_q": exact_chi2(p, q),
    }


# ---------------------------------------------------------------------------
# Finite-state discrete-time Jarzynski equality (brute-force path enumeration, exact rationals)
# ---------------------------------------------------------------------------


def _validate_protocol(
    weights: Sequence[Sequence[Fraction]], kernels: Sequence[Sequence[Sequence[Fraction]]]
) -> tuple[int, int]:
    if len(weights) < 1 or len(kernels) != len(weights) - 1:
        raise ValueError("need n+1 weight vectors and n kernels")
    k = len(weights[0])
    if k < 1 or any(len(w) != k for w in weights):
        raise ValueError("weight vectors must be non-empty and of equal length")
    if any(v <= 0 for w in weights for v in w):
        raise ValueError("Boltzmann weights must be strictly positive")
    for kern in kernels:
        if len(kern) != k or any(len(row) != k for row in kern):
            raise ValueError("kernels must be k x k")
        for row in kern:
            if any(v < 0 for v in row) or sum(row, Fraction(0)) != 1:
                raise ValueError("kernel rows must be probability vectors")
    return len(kernels), k


def metropolis_kernel(weights: Sequence[Fraction]) -> list[list[Fraction]]:
    """Metropolis kernel with uniform proposals; leaves ``weights / sum(weights)`` invariant."""
    k = len(weights)
    kern = [[Fraction(0)] * k for _ in range(k)]
    for x in range(k):
        for y in range(k):
            if x != y:
                kern[x][y] = min(Fraction(1), weights[y] / weights[x]) / k
        kern[x][x] = 1 - sum(kern[x], Fraction(0))
    return kern


def heat_bath_kernel(weights: Sequence[Fraction]) -> list[list[Fraction]]:
    """Heat-bath kernel ``K(x, y) = weights[y] / Z``; leaves the Boltzmann law invariant."""
    z = sum(weights, Fraction(0))
    return [[w / z for w in weights] for _ in weights]


def protocol_path_statistics(
    weights: Sequence[Sequence[Fraction | int | str]],
    kernels: Sequence[Sequence[Sequence[Fraction | int | str]]],
) -> dict[str, Fraction]:
    """Enumerate every path ``x_0..x_n`` exactly.

    ``weights[t][x] = exp(-beta U_t(x))`` (positive); initial law ``weights[0] / Z_0``; work factor
    ``exp(-beta (U_{t+1}(x_t) - U_t(x_t))) = weights[t+1][x_t] / weights[t][x_t]``; transitions
    ``kernels[t]`` (from step ``t`` to ``t+1``). Returns total probability, ``E[exp(-beta W)]``
    and ``Z_n / Z_0`` (equal iff the kernels leave the Boltzmann laws invariant).
    """
    wts = [[Fraction(v) for v in w] for w in weights]
    kers = [[[Fraction(v) for v in row] for row in kern] for kern in kernels]
    n, k = _validate_protocol(wts, kers)
    z0 = sum(wts[0], Fraction(0))
    total = Fraction(0)
    expect = Fraction(0)
    for path in itertools.product(range(k), repeat=n + 1):
        prob = wts[0][path[0]] / z0
        factor = Fraction(1)
        for t in range(n):
            prob *= kers[t][path[t]][path[t + 1]]
            factor *= wts[t + 1][path[t]] / wts[t][path[t]]
        total += prob
        expect += prob * factor
    return {
        "total_probability": total,
        "mean_exp_neg_work": expect,
        "z_ratio": sum(wts[n], Fraction(0)) / z0,
    }


def staging_surrogate(delta: Sequence[Fraction | int | str]) -> Fraction:
    """Surrogate staging objective ``sum_k delta_k^2`` for step widths summing to 1."""
    d = [Fraction(v) for v in delta]
    if not d:
        raise ValueError("delta must be non-empty")
    if sum(d, Fraction(0)) != 1:
        raise ValueError("step widths must sum to 1")
    return sum((v * v for v in d), Fraction(0))
