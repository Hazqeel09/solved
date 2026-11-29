"""Exact certificates and evaluators for multi-drug synergy and resistance-escape barriers.

Matches the Lean 4 formalization in ``Formal.Biophysics.DrugResist``:
- Global Bliss independence vs. Loewe additivity Hill phase diagram and exact crossover curve
- Multi-drug orthogonal genetic barrier vs. cross-resistance collapse
- Eigen sharp-peak quasispecies error-threshold phase transition
- Broad-spectrum multi-serotype Log-Sum-Exp minimax sandwich and adversarial KL duality
- Minimum biochemical selectivity ratio law for Hill therapeutic windows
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
    """Exact crossover dose lambda*(t, h) = ((1 + t)^h - 1 - t^h)^(1/h) / t for h > 1."""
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
    """Exact steady-state master-sequence fraction in Eigen's sharp-peak model."""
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
    """Exact minimum selectivity ratio IC50_tox / IC50_eff for a nonempty therapeutic window."""
    if h_eff <= 0.0 or h_tox <= 0.0 or not (0.0 < eps < 1.0) or not (0.0 < delta < 1.0):
        raise ValueError("Hill slopes must be > 0 and eps, delta in (0, 1)")
    return ((1.0 - eps) / eps) ** (1.0 / h_eff) * ((1.0 - delta) / delta) ** (1.0 / h_tox)
