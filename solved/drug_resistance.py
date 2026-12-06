"""Evaluators and independent oracles for combination-pharmacology and resistance bounds.

Corresponds to the Lean 4 statements in ``Formal.Biophysics.DrugResist``:
- Bliss independence vs. Loewe additivity for equal-slope Hill curves and the ray crossover
- orthogonal multi-drug mutation barrier vs. a shared cross-resistance class
- the sharp-peak quasispecies replicator equation, its fixed point and threshold
- the log-sum-exp variant-potency score with its Gibbs variational form
- the selectivity-ratio criterion for a Hill therapeutic window
``Fraction`` functions are exact; ``float`` functions are numerical helpers (not certificates).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def bliss_eff(a: float, b: float, h: float) -> float:
    """Bliss independence combined effect 1 - 1 / ((1 + a^h)(1 + b^h))."""
    if a <= 0.0 or b <= 0.0 or h <= 0.0:
        raise ValueError("a, b, and h must be strictly positive")
    return 1.0 - 1.0 / ((1.0 + a**h) * (1.0 + b**h))


def loewe_eff(a: float, b: float, h: float) -> float:
    """Loewe additivity combined effect 1 - 1 / (1 + (a + b)^h) for shared Hill slope h."""
    if a <= 0.0 or b <= 0.0 or h <= 0.0:
        raise ValueError("a, b, and h must be strictly positive")
    return 1.0 - 1.0 / (1.0 + (a + b) ** h)


def bliss_loewe_crossover_ray(t: float, h: float) -> float:
    """Crossover dose lambda*(t, h) = ((1 + t)^h - 1 - t^h)^(1/h) / t for h > 1."""
    if t <= 0.0 or h <= 1.0:
        raise ValueError("t must be > 0 and h must be > 1")
    return ((1.0 + t) ** h - 1.0 - t**h) ** (1.0 / h) / t


def bliss_loewe_quadratic_exact(a: Fraction, b: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Exact rational (E_Bliss, E_Loewe, E_Bliss - E_Loewe) at Hill slope h = 2."""
    if a <= 0 or b <= 0:
        raise ValueError("a and b must be strictly positive")
    eb = 1 - Fraction(1, 1) / ((1 + a**2) * (1 + b**2))
    el = 1 - Fraction(1, 1) / (1 + (a + b) ** 2)
    return eb, el, eb - el


@dataclass(frozen=True)
class CrossResistanceCert:
    """Exact rational comparison of orthogonal vs. cross-resistant k-drug escape."""

    p_orth: Fraction
    p_cross: Fraction
    pop_esc_orth: Fraction
    pop_esc_cross: Fraction
    amplification_ratio: Fraction


def cross_resistance_cert_exact(
    n_pop: int,
    k: int,
    mu: Fraction,
    rho: Fraction,
) -> CrossResistanceCert:
    """Compute exact rational orthogonal vs. cross-resistant population escape probabilities."""
    if n_pop < 1 or k < 1:
        raise ValueError("n_pop and k must be >= 1")
    if not (0 < mu < 1) or not (0 < rho <= 1):
        raise ValueError("mu must be in (0, 1) and rho in (0, 1]")
    p_orth = mu**k
    p_cross = 1 - (1 - rho * mu) * (1 - p_orth)
    pop_orth = 1 - (1 - p_orth) ** n_pop
    pop_cross = 1 - (1 - p_cross) ** n_pop
    return CrossResistanceCert(
        p_orth=p_orth,
        p_cross=p_cross,
        pop_esc_orth=pop_orth,
        pop_esc_cross=pop_cross,
        amplification_ratio=p_cross / p_orth,
    )


def eigen_master_exact(sigma: Fraction, q: Fraction, length: int) -> Fraction:
    """Nonzero fixed point ``(sigma Q - 1)/(sigma - 1)``, ``Q = q^L``, of the sharp-peak replicator
    equation if ``sigma Q > 1``, else ``0`` (the only fixed point of the field in [0, 1]).

    The ``if`` here only selects which fixed point lies in [0, 1]; the Lean theorem
    ``eigen_error_threshold`` derives the fixed-point structure from the replicator field.
    """
    if length < 1 or sigma <= 1 or not (0 < q < 1):
        raise ValueError("Need length >= 1, sigma > 1, and 0 < q < 1")
    prod = sigma * (q**length)
    return (prod - 1) / (sigma - 1) if prod > 1 else Fraction(0)


def broad_spectrum_lse(
    weights: list[float], scores: list[float], beta: float
) -> tuple[float, list[float]]:
    """Return (S_beta(s), adversarial tilted distribution q*) for variant potency profile s."""
    if not weights or len(weights) != len(scores):
        raise ValueError("weights and scores must be nonempty and equal length")
    if beta <= 0.0 or any(w <= 0.0 for w in weights) or abs(sum(weights) - 1.0) > 1e-12:
        raise ValueError("beta must be > 0 and weights must be positive summing to 1")
    raw = [w * math.exp(-beta * s) for w, s in zip(weights, scores, strict=True)]
    z = sum(raw)
    return -math.log(z) / beta, [r / z for r in raw]


def min_selectivity_ratio(
    h_eff: float,
    h_tox: float,
    eps: float,
    delta: float,
) -> float:
    """Minimum selectivity ratio IC50_tox / IC50_eff for a nonempty therapeutic window."""
    if h_eff <= 0.0 or h_tox <= 0.0 or not (0.0 < eps < 1.0) or not (0.0 < delta < 1.0):
        raise ValueError("Hill slopes must be > 0 and eps, delta in (0, 1)")
    return ((1.0 - eps) / eps) ** (1.0 / h_eff) * ((1.0 - delta) / delta) ** (1.0 / h_tox)


def peak_field(sigma: Fraction, q_master: Fraction, x: Fraction) -> Fraction:
    """Replicator field ``x (sigma Q - 1 - (sigma - 1) x)`` for the master fraction x."""
    return x * (sigma * q_master - 1 - (sigma - 1) * x)


def peak_trajectory(
    sigma: float, q_master: float, x0: float, t_end: float, steps: int = 20000
) -> float:
    """Integrate the replicator ODE with classical RK4 (float oracle, not a certificate)."""
    if sigma <= 1.0 or q_master <= 0.0 or not (0.0 <= x0 <= 1.0) or t_end < 0.0 or steps < 1:
        raise ValueError("need sigma > 1, Q > 0, x0 in [0, 1], t_end >= 0, steps >= 1")

    def f(x: float) -> float:
        return x * (sigma * q_master - 1.0 - (sigma - 1.0) * x)

    h = t_end / steps
    x = x0
    for _ in range(steps):
        k1 = f(x)
        k2 = f(x + 0.5 * h * k1)
        k3 = f(x + 0.5 * h * k2)
        k4 = f(x + h * k3)
        x += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6.0
    return x


def hamming_class_master_fraction(
    sigma: float, q: float, length: int, iterations: int = 20000
) -> float:
    """Master fraction of the full single-peak quasispecies including back-mutation.

    Classes are Hamming distances 0..L from the master; each site is copied correctly with
    probability q (binary alphabet), the master has fitness sigma and all others 1. The dominant
    eigenvector of ``W_ji = P(i -> j) f_i`` is found by power iteration (float oracle).
    """
    if length < 1 or sigma <= 1.0 or not (0.0 < q < 1.0):
        raise ValueError("need length >= 1, sigma > 1, 0 < q < 1")
    p = 1.0 - q
    n = length + 1
    trans = [[0.0] * n for _ in range(n)]  # trans[j][i] = P(class i -> class j)
    for i in range(n):
        for a in range(i + 1):
            pa = math.comb(i, a) * p**a * q ** (i - a)
            for b in range(length - i + 1):
                pb = math.comb(length - i, b) * p**b * q ** (length - i - b)
                trans[i - a + b][i] += pa * pb
    fit = [sigma] + [1.0] * length
    vec = [1.0 / n] * n
    for _ in range(iterations):
        new = [sum(trans[j][i] * fit[i] * vec[i] for i in range(n)) for j in range(n)]
        z = sum(new)
        new = [v / z for v in new]
        if max(abs(a - b) for a, b in zip(new, vec, strict=True)) < 1e-15:
            vec = new
            break
        vec = new
    return vec[0]


def loewe_effect_isobole(a: float, b: float, h: float) -> float:
    """Loewe effect from the isobole equation ``a/D(E) + b/D(E) = 1`` solved by bisection.

    ``D(E) = (E / (1 - E))^(1/h)`` is the normalized dose giving effect E on a unit-IC50 Hill
    curve; independent of the closed form ``loewe_eff``.
    """
    if a <= 0.0 or b <= 0.0 or h <= 0.0:
        raise ValueError("a, b, and h must be strictly positive")
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid <= 0.0 or mid >= 1.0:
            break
        d = (mid / (1.0 - mid)) ** (1.0 / h)
        # isobole sum a/D + b/D decreases as E grows; target 1
        if (a + b) / d > 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def population_escape_enumerated(n_pop: int, p_lineage: Fraction) -> Fraction:
    """P(at least one of n independent lineages escapes) by enumerating all 2^n outcomes."""
    if n_pop < 1 or not (0 <= p_lineage <= 1):
        raise ValueError("n_pop >= 1 and p_lineage in [0, 1] required")
    total = Fraction(0)
    for mask in range(1, 1 << n_pop):
        ones = bin(mask).count("1")
        total += p_lineage**ones * (1 - p_lineage) ** (n_pop - ones)
    return total


def lse_objective(weights: list[float], scores: list[float], q: list[float], beta: float) -> float:
    """Gibbs objective ``sum q s + KL(q || w) / beta`` minimized by the tilted distribution."""
    if not (len(weights) == len(scores) == len(q)) or beta <= 0.0:
        raise ValueError("equal lengths and beta > 0 required")
    if any(v <= 0.0 for v in weights) or any(v <= 0.0 for v in q):
        raise ValueError("weights and q must be strictly positive")
    mean = sum(a * b for a, b in zip(q, scores, strict=True))
    kl = sum(a * math.log(a / w) for a, w in zip(q, weights, strict=True))
    return mean + kl / beta
