"""Finite-space KL, χ² and Gibbs bounds for proxy over-optimization, and tilting-curve phase transitions.

Companion to ``results/variational-goodhart-bounds/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Stats/GoodhartBounds.lean``.

Exact ``fractions.Fraction`` arithmetic is used for discrete means, variances, covariances,
Pearson χ²-divergence, Kish relative effective sample size (ESS), multi-proxy ensemble variance
quadratic forms, and conditional top-α event distributions. Numerically stable transcendental
routines evaluate Gibbs tilts, cumulant generating functions, KL / Rényi divergences, Bernoulli-KL
bounds for bounded errors, the two-point variance-separation witness, and the zero-covariance
Goodhart peak β*.
"""

from __future__ import annotations

import math
from collections.abc import Collection, Sequence
from fractions import Fraction


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def _validate_pmf(
    name: str,
    probs: Sequence[Fraction | int | float | str],
    *,
    strictly_positive: bool = False,
) -> list[Fraction]:
    if not probs:
        raise ValueError(f"{name} must be non-empty")
    out = [_to_fraction(name, v) for v in probs]
    for i, p in enumerate(out):
        if strictly_positive and p <= 0:
            raise ValueError(f"{name}[{i}] must be strictly positive, got {p}")
        if not strictly_positive and p < 0:
            raise ValueError(f"{name}[{i}] must be non-negative, got {p}")
    if sum(out, Fraction(0)) != 1:
        raise ValueError(f"{name} must sum to 1, got {sum(out, Fraction(0))}")
    return out


def _validate_vector(
    name: str,
    values: Sequence[Fraction | int | float | str],
    length: int,
) -> list[Fraction]:
    if len(values) != length:
        raise ValueError(f"{name} length {len(values)} does not match support size {length}")
    return [_to_fraction(name, v) for v in values]


# ---------------------------------------------------------------------------
# Exact rational moments, Pearson χ²-divergence, and Kish relative ESS
# ---------------------------------------------------------------------------


def exact_mean(
    p: Sequence[Fraction | int | float | str],
    f: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact expectation ``E_p[f] = sum_x p(x) * f(x)``."""
    pf = _validate_pmf("p", p)
    ff = _validate_vector("f", f, len(pf))
    return sum((pi * fi for pi, fi in zip(pf, ff)), Fraction(0))


def exact_covariance(
    p: Sequence[Fraction | int | float | str],
    f: Sequence[Fraction | int | float | str],
    g: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact covariance ``Cov_p(f, g)``."""
    pf = _validate_pmf("p", p)
    ff = _validate_vector("f", f, len(pf))
    gf = _validate_vector("g", g, len(pf))
    mf = sum((pi * fi for pi, fi in zip(pf, ff)), Fraction(0))
    mg = sum((pi * gi for pi, gi in zip(pf, gf)), Fraction(0))
    return sum((pi * (fi - mf) * (gi - mg) for pi, fi, gi in zip(pf, ff, gf)), Fraction(0))


def exact_variance(
    p: Sequence[Fraction | int | float | str],
    f: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact variance ``Var_p(f)``."""
    return exact_covariance(p, f, f)


def exact_chi2_divergence(
    q: Sequence[Fraction | int | float | str],
    p: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact Pearson ``χ²(q ‖ p) = sum_x p(x) * (q(x)/p(x) - 1)^2``."""
    pf = _validate_pmf("p", p, strictly_positive=True)
    qf = _validate_pmf("q", q)
    if len(qf) != len(pf):
        raise ValueError("q and p must have the same length")
    return sum((pi * (qi / pi - 1) ** 2 for qi, pi in zip(qf, pf)), Fraction(0))


def exact_relative_ess(
    q: Sequence[Fraction | int | float | str],
    p: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact relative Kish ESS ``ESS_rel(q ‖ p) = 1 / sum_x (q(x)^2 / p(x))``."""
    pf = _validate_pmf("p", p, strictly_positive=True)
    qf = _validate_pmf("q", q)
    if len(qf) != len(pf):
        raise ValueError("q and p must have the same length")
    denom = sum((qi * qi / pi for qi, pi in zip(qf, pf)), Fraction(0))
    return Fraction(1) / denom


def exact_chi2_extremal_error(
    q: Sequence[Fraction | int | float | str],
    p: Sequence[Fraction | int | float | str],
) -> list[Fraction]:
    """Exact extremal error ``ε*(x) = q(x)/p(x) - 1`` attaining the χ² / ESS rescue bound."""
    pf = _validate_pmf("p", p, strictly_positive=True)
    qf = _validate_pmf("q", q)
    if len(qf) != len(pf):
        raise ValueError("q and p must have the same length")
    return [qi / pi - 1 for qi, pi in zip(qf, pf)]


def exact_conditional_pmf(
    p: Sequence[Fraction | int | float | str],
    event_indices: Collection[int],
) -> tuple[list[Fraction], Fraction]:
    """Exact conditional distribution ``q_E(x) = p(x)/p(E)`` on ``E`` and event mass ``p(E)``."""
    pf = _validate_pmf("p", p, strictly_positive=True)
    idx = set(event_indices)
    if not idx or any(not (0 <= i < len(pf)) for i in idx):
        raise ValueError("event_indices must be a non-empty subset of {0, ..., n-1}")
    mass = sum((pf[i] for i in idx), Fraction(0))
    q_e = [pf[i] / mass if i in idx else Fraction(0) for i in range(len(pf))]
    return q_e, mass


def exact_consensus_variance(
    p: Sequence[Fraction | int | float | str],
    errors: Sequence[Sequence[Fraction | int | float | str]],
    weights: Sequence[Fraction | int | float | str],
) -> Fraction:
    """Exact variance ``Var_p(sum_k w_k * ε_k)`` via the error covariance quadratic form."""
    pf = _validate_pmf("p", p, strictly_positive=True)
    if not errors or len(errors) != len(weights):
        raise ValueError("errors and weights must be non-empty sequences of equal length")
    wf = [_to_fraction("weights", w) for w in weights]
    ef = [_validate_vector("error", err, len(pf)) for err in errors]
    k = len(wf)
    total = Fraction(0)
    for i in range(k):
        for j in range(k):
            total += wf[i] * wf[j] * exact_covariance(pf, ef[i], ef[j])
    return total


def exact_equicorrelated_variance_floor(
    k: int,
    sigma_sq: Fraction | int | float | str,
    rho: Fraction | int | float | str,
) -> tuple[Fraction, Fraction]:
    """Return ``(uniform_variance, echo_chamber_floor)`` for ``k`` equicorrelated proxies."""
    if k <= 0:
        raise ValueError(f"k must be >= 1, got {k}")
    s2 = _to_fraction("sigma_sq", sigma_sq)
    r = _to_fraction("rho", rho)
    if s2 < 0:
        raise ValueError(f"sigma_sq must be >= 0, got {s2}")
    if r > 1 or (k > 1 and r < Fraction(-1, k - 1)):
        raise ValueError(f"correlation rho={r} invalid for k={k}")
    uniform_var = s2 * (r + (1 - r) / k)
    echo_floor = s2 * max(r, Fraction(0))
    return uniform_var, echo_floor


# ---------------------------------------------------------------------------
# Transcendental divergences, Gibbs tilting, and Goodhart phase transitions
# ---------------------------------------------------------------------------


def kl_divergence(q: Sequence[float], p: Sequence[float]) -> float:
    """Kullback–Leibler divergence ``KL(q ‖ p)``."""
    if len(q) != len(p) or not q:
        raise ValueError("q and p must be non-empty sequences of equal length")
    total = 0.0
    for qi, pi in zip(q, p):
        if pi <= 0.0 or qi < 0.0:
            raise ValueError("require p > 0 and q >= 0")
        if qi > 0.0:
            total += qi * math.log(qi / pi)
    return total


def binary_kl(a: float, b: float) -> float:
    """Binary KL divergence ``kl(a ‖ b)`` for ``a ∈ [0, 1]``, ``b ∈ (0, 1)``."""
    if not (0.0 <= a <= 1.0 and 0.0 < b < 1.0):
        raise ValueError(f"invalid probabilities a={a}, b={b}")
    out = 0.0
    if a > 0.0:
        out += a * math.log(a / b)
    if a < 1.0:
        out += (1.0 - a) * math.log((1.0 - a) / (1.0 - b))
    return out


def renyi_divergence(r: float, q: Sequence[float], p: Sequence[float]) -> float:
    """Order-``r`` Rényi divergence ``D_r(q ‖ p)`` for ``r > 1``."""
    if r <= 1.0:
        raise ValueError(f"Rényi order r must be > 1, got {r}")
    if len(q) != len(p) or not q:
        raise ValueError("q and p must be non-empty sequences of equal length")
    s = 0.0
    for qi, pi in zip(q, p):
        if pi <= 0.0 or qi < 0.0:
            raise ValueError("require p > 0 and q >= 0")
        if qi > 0.0:
            s += pi * ((qi / pi) ** r)
    return math.log(s) / (r - 1.0)


def gibbs_cgf(p: Sequence[float], g: Sequence[float], beta: float) -> float:
    """Log-sum-exp stabilized cumulant generating function ``Λ_g(β) = ln E_p[e^{β g}]``."""
    if len(p) != len(g) or not p:
        raise ValueError("p and g must be non-empty sequences of equal length")
    shift = max(beta * gi for gi in g)
    s = sum(pi * math.exp(beta * gi - shift) for pi, gi in zip(p, g))
    return shift + math.log(s)


def gibbs_tilt(p: Sequence[float], g: Sequence[float], beta: float) -> list[float]:
    """Numerically stable Gibbs exponential tilt ``P_β(x) ∝ p(x) e^{β g(x)}``."""
    if len(p) != len(g) or not p:
        raise ValueError("p and g must be non-empty sequences of equal length")
    shift = max(beta * gi for gi in g)
    unnorm = [pi * math.exp(beta * gi - shift) for pi, gi in zip(p, g)]
    z = sum(unnorm)
    return [w / z for w in unnorm]


def mean_float(p: Sequence[float], f: Sequence[float]) -> float:
    return sum(pi * fi for pi, fi in zip(p, f))


def cov_float(p: Sequence[float], f: Sequence[float], g: Sequence[float]) -> float:
    mf = mean_float(p, f)
    mg = mean_float(p, g)
    return sum(pi * (fi - mf) * (gi - mg) for pi, fi, gi in zip(p, f, g))


def two_point_variance_separation_witness(
    kl_budget: float,
    sigma: float,
    target_damage: float,
) -> tuple[list[float], list[float], list[float]]:
    """Construct a 2-state witness for the two-point KL-versus-variance separation (Lean ``kl_two_point_variance_separation``).

    Uses the minimal exponential scale ``T`` (growing only logarithmically in
    ``target_damage / (sigma * kl_budget)``, avoiding IEEE-754 underflow) with
    ``p1 = exp(-T)`` and ``q1 = min(0.5, kl_budget / (2 * T))`` so that:
    ``E_p[eps] = 0``, ``Var_p(eps) = sigma^2``, ``KL(q ‖ p) <= kl_budget``,
    ``E_q[eps] >= target_damage``, and ``E_q[eps] = sigma * sqrt(chi2(q ‖ p))``.
    """
    if kl_budget <= 0.0 or sigma <= 0.0 or target_damage <= 0.0:
        raise ValueError("kl_budget, sigma, and target_damage must be strictly positive")
    big_t = max(4.0, 2.0 * kl_budget)
    for _ in range(200):
        if big_t > 650.0:
            raise OverflowError("required rare-event probability underflows IEEE-754 float64")
        p1 = math.exp(-big_t)
        q1 = min(0.5, kl_budget / (2.0 * big_t))
        if p1 < 0.5 * q1:
            p = [1.0 - p1, p1]
            q = [1.0 - q1, q1]
            damage = sigma * (q1 - p1) / math.sqrt(p1 * (1.0 - p1))
            if kl_divergence(q, p) <= kl_budget and damage >= target_damage:
                eps = [
                    -sigma * math.sqrt(p1 / (1.0 - p1)),
                    sigma * math.sqrt((1.0 - p1) / p1),
                ]
                return p, q, eps
        big_t = max(big_t + 2.0, big_t * 1.25)
    raise RuntimeError("failed to construct two-point separation witness within iteration limit")


def find_goodhart_peak(
    p: Sequence[float],
    g: Sequence[float],
    u: Sequence[float],
    *,
    beta_hi: float = 100.0,
    tol: float = 1e-11,
) -> tuple[float, float, float]:
    """Locate the first zero-covariance Goodhart peak ``(β*, E_{P_{β*}}[u], KL(P_{β*} ‖ p))``.

    Requires ``Cov_p(u, g) > 0`` and ``Cov_{P_{beta_hi}}(u, g) < 0`` (automatically expanding
    ``beta_hi`` if needed when the proxy-maximizing slice is a Goodhart trap).
    """
    if cov_float(p, u, g) <= 0.0:
        raise ValueError("baseline covariance Cov_p(u, g) must be strictly positive")
    lo = 0.0
    hi = float(beta_hi)
    while cov_float(gibbs_tilt(p, g, hi), u, g) >= 0.0:
        hi *= 2.0
        if hi > 1e6:
            raise ValueError("no negative-covariance Goodhart reversal found up to beta=1e6")
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if cov_float(gibbs_tilt(p, g, mid), u, g) > 0.0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= tol * max(1.0, mid):
            break
    beta_star = 0.5 * (lo + hi)
    p_star = gibbs_tilt(p, g, beta_star)
    return beta_star, mean_float(p_star, u), kl_divergence(p_star, p)
