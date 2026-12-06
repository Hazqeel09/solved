"""Generator-vs-selector bookkeeping, Best-of-K thresholds, layer-cake expectations, scorer noise."""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from .mpmath_scope import iv_workdps


def regret_decomposition(
    weights: Sequence[Fraction],
    q_sel: Sequence[Fraction],
    q_max: Sequence[Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    """Return exact (total_shortfall, generator_ceiling_gap, selector_regret)."""
    if not weights or len(weights) != len(q_sel) or len(weights) != len(q_max):
        raise ValueError("weights, q_sel, and q_max must be non-empty of equal length")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must form a probability distribution")
    for s, m in zip(q_sel, q_max, strict=True):
        if s > m or m > 1:
            raise ValueError("must satisfy q_sel <= q_max <= 1")
    e_sel = sum(w * s for w, s in zip(weights, q_sel, strict=True))
    e_max = sum(w * m for w, m in zip(weights, q_max, strict=True))
    return 1 - e_sel, 1 - e_max, e_max - e_sel


def min_samples_exact(p: Fraction, delta: Fraction) -> int:
    """Smallest integer n >= 0 with (1 - p)^n <= delta, found by exact search.

    Modelling assumption: n independent draws, each a hit with probability p, so the probability
    of at least one hit is 1 - (1 - p)^n.
    """
    if not (0 < p < 1) or not (0 < delta < 1):
        raise ValueError("p and delta must lie strictly in (0, 1)")
    n = 0
    miss = Fraction(1)
    while miss > delta:
        miss *= 1 - p
        n += 1
    return n


def best_of_k_sample_sandwich(p: Fraction, delta: Fraction, dps: int = 40):
    """Return mpmath interval enclosures (lower, K_star, upper) of

    ((1-p)/p) ln(1/delta) <= K* = ln(1/delta) / (-ln(1-p)) <= (1/p) ln(1/delta).

    Interval arithmetic gives rigorous enclosures; no floating-point equality is used.
    """
    from mpmath import iv

    if not (0 < p < 1) or not (0 < delta < 1):
        raise ValueError("p and delta must lie strictly in (0, 1)")
    with iv_workdps(dps):
        pi = iv.mpf(p.numerator) / iv.mpf(p.denominator)
        di = iv.mpf(delta.numerator) / iv.mpf(delta.denominator)
        log_inv = iv.log(1 / di)
        k_star = log_inv / (-iv.log(1 - pi))
        lower = ((1 - pi) / pi) * log_inv
        upper = (1 / pi) * log_inv
        return lower, k_star, upper


def best_of_k_expected_max(
    deltas: Sequence[Fraction], cdfs: Sequence[Fraction], k: int
) -> Fraction:
    """Layer-cake form sum_j delta_j * (1 - F_j^k) used in the Lean theorem."""
    if k < 0:
        raise ValueError("k must be non-negative")
    if len(deltas) != len(cdfs):
        raise ValueError("deltas and cdfs must have equal length")
    if any(d < 0 for d in deltas) or sum(deltas) > 1:
        raise ValueError("deltas must be nonnegative with sum <= 1")
    if any(f < 0 or f > 1 for f in cdfs):
        raise ValueError("cdfs must lie in [0, 1]")
    return sum(d * (1 - f**k) for d, f in zip(deltas, cdfs, strict=True))


def _validate_distribution(values: Sequence[Fraction], probs: Sequence[Fraction]) -> None:
    if not values or len(values) != len(probs):
        raise ValueError("values and probs must be non-empty of equal length")
    if any(v < 0 or v > 1 for v in values):
        raise ValueError("values must lie in [0, 1]")
    if any(q < 0 for q in probs) or sum(probs) != 1:
        raise ValueError("probs must form a probability distribution")


def layer_cake_parameters(
    values: Sequence[Fraction], probs: Sequence[Fraction]
) -> tuple[list[Fraction], list[Fraction]]:
    """Convert a finite distribution on [0, 1] into the (Delta_j, F_j) of the layer-cake form.

    With distinct sorted values v_1 < ... < v_n, v_0 = 0 and F_j = P(X <= v_{j-1}), one has
    E[max of k i.i.d. draws] = sum_j (v_j - v_{j-1}) (1 - F_j^k).
    """
    _validate_distribution(values, probs)
    mass: dict[Fraction, Fraction] = {}
    for v, q in zip(values, probs, strict=True):
        mass[v] = mass.get(v, Fraction(0)) + q
    deltas: list[Fraction] = []
    cdfs: list[Fraction] = []
    prev_v = Fraction(0)
    cum = Fraction(0)
    for v in sorted(mass):
        deltas.append(v - prev_v)
        cdfs.append(cum)
        cum += mass[v]
        prev_v = v
    return deltas, cdfs


def expected_max_bruteforce(
    values: Sequence[Fraction], probs: Sequence[Fraction], k: int
) -> Fraction:
    """Exact E[max of k i.i.d. draws] by enumerating all |support|^k outcomes (independent oracle)."""
    from itertools import product

    _validate_distribution(values, probs)
    if k < 1:
        raise ValueError("k must be at least 1")
    total = Fraction(0)
    for outcome in product(range(len(values)), repeat=k):
        weight = Fraction(1)
        for idx in outcome:
            weight *= probs[idx]
        total += weight * max(values[idx] for idx in outcome)
    return total


def capture_fraction(mu_rand: Fraction, mu_sel: Fraction, mu_oracle: Fraction) -> Fraction:
    """Exact normalized capture fraction (mu_sel - mu_rand) / (mu_oracle - mu_rand)."""
    if not (mu_rand <= mu_sel <= mu_oracle) or mu_rand >= mu_oracle:
        raise ValueError("must satisfy mu_rand <= mu_sel <= mu_oracle and mu_rand < mu_oracle")
    return (mu_sel - mu_rand) / (mu_oracle - mu_rand)


def scorer_noise_regret(
    true_q: Sequence[Fraction], noisy_s: Sequence[Fraction], prefer_last: bool = False
) -> tuple[int, int, Fraction, Fraction]:
    """Return (k_opt, k_sel, regret, max_abs_scorer_error).

    k_sel is an argmax of the noisy scores; ties are broken towards the lowest index, or towards the
    highest index when ``prefer_last`` is true (the Lean bound holds for every tie-breaking).
    """
    if not true_q or len(true_q) != len(noisy_s):
        raise ValueError("true_q and noisy_s must be non-empty of equal length")
    k_opt = max(range(len(true_q)), key=lambda i: true_q[i])
    if prefer_last:
        k_sel = max(range(len(noisy_s)), key=lambda i: (noisy_s[i], i))
    else:
        k_sel = max(range(len(noisy_s)), key=lambda i: noisy_s[i])
    regret = true_q[k_opt] - true_q[k_sel]
    max_err = max(abs(s - q) for q, s in zip(true_q, noisy_s, strict=True))
    return k_opt, k_sel, regret, max_err
