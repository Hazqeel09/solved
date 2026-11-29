"""Exact correlated portfolio hit-probability bounds and submodular certificates.

Companion to ``results/correlated-portfolio-bounds/PROOF.md`` and the Lean 4 / Mathlib
formalization in ``formal/Formal/Stats/PortfolioBounds.lean``.

All discrete probability, moment-envelope, and union-bound routines use exact
``fractions.Fraction`` arithmetic so certificates and extremal witnesses are free
from floating-point rounding error.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from typing import TypeVar

T = TypeVar("T")
W = TypeVar("W")


def _to_fraction(name: str, value: Fraction | int | float | str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    if isinstance(value, float):
        return Fraction(str(value))
    raise TypeError(f"{name} must be rational-convertible, got {type(value).__name__}")


def _check_prob_corr(
    p: Fraction | int | float | str,
    rho: Fraction | int | float | str,
    k: int,
) -> tuple[Fraction, Fraction, int]:
    pf = _to_fraction("p", p)
    rf = _to_fraction("rho", rho)
    ki = int(k)
    if not Fraction(0) < pf < Fraction(1):
        raise ValueError(f"p must lie in (0, 1), got {pf}")
    if not Fraction(0) <= rf <= Fraction(1):
        raise ValueError(f"rho must lie in [0, 1], got {rf}")
    if ki < 1:
        raise ValueError(f"k must be at least 1, got {ki}")
    return pf, rf, ki


def portfolio_hit_probability(
    weights: Mapping[W, Fraction | int],
    hit_events: Mapping[T, Iterable[W]],
    selection: Iterable[T],
) -> Fraction:
    """Exact probability ``F(S) = sum_{w in Union_{i in S} H_i} mu(w)``."""
    mu = {w: _to_fraction("weight", val) for w, val in weights.items()}
    if any(v < 0 for v in mu.values()):
        raise ValueError("weights must be non-negative")
    covered: set[W] = set()
    for item in selection:
        covered.update(hit_events[item])
    return sum((mu[w] for w in covered), Fraction(0))


def binomial_moments(
    weights: Mapping[W, Fraction | int],
    hit_events: Mapping[T, Iterable[W]],
    selection: Sequence[T],
) -> tuple[Fraction, Fraction]:
    """Return exact ``(S1, two_S2)`` where ``S1 = sum_i P(H_i)`` and ``two_S2 = sum_{i!=j} P(H_i & H_j)``."""
    mu = {w: _to_fraction("weight", val) for w, val in weights.items()}
    if any(v < 0 for v in mu.values()):
        raise ValueError("weights must be non-negative")
    items = list(dict.fromkeys(selection))
    sets = {i: frozenset(hit_events[i]) for i in items}
    s1 = sum((sum((mu[w] for w in sets[i]), Fraction(0)) for i in items), Fraction(0))
    two_s2 = Fraction(0)
    for i in items:
        si = sets[i]
        for j in items:
            if i == j:
                continue
            two_s2 += sum((mu[w] for w in si & sets[j]), Fraction(0))
    return s1, two_s2


def dawson_sankoff_lower(
    s1: Fraction | int, two_s2: Fraction | int, m: int | None = None
) -> Fraction:
    """Sharp Dawson–Sankoff (1967) lower bound ``2/(m+1) * S1 - 1/(m(m+1)) * (2*S2)``.

    If ``m`` is omitted, uses the exact maximizer ``m* = floor(two_S2 / S1) + 1`` when ``S1 > 0``.
    """
    s1f = _to_fraction("s1", s1)
    ts2f = _to_fraction("two_s2", two_s2)
    if s1f < 0 or ts2f < 0:
        raise ValueError("S1 and two_S2 must be non-negative")
    if s1f == 0:
        return Fraction(0)
    if m is None:
        m = int(ts2f // s1f) + 1
    if m < 1:
        raise ValueError(f"m must be a positive integer, got {m}")
    return Fraction(2, m + 1) * s1f - Fraction(1, m * (m + 1)) * ts2f


def chung_erdos_lower(s1: Fraction | int, two_s2: Fraction | int) -> Fraction:
    """Chung–Erdős (1952) second-moment lower bound ``S1^2 / (S1 + two_S2)``."""
    s1f = _to_fraction("s1", s1)
    ts2f = _to_fraction("two_s2", two_s2)
    if s1f < 0 or ts2f < 0:
        raise ValueError("S1 and two_S2 must be non-negative")
    if s1f == 0:
        return Fraction(0)
    return (s1f * s1f) / (s1f + ts2f)


def hunter_worsley_chain_upper(
    weights: Mapping[W, Fraction | int],
    hit_events: Mapping[T, Iterable[W]],
    ordered_selection: Sequence[T],
) -> Fraction:
    """Hunter–Worsley chain upper bound ``sum_r P(A_r) - sum_{r < k-1} P(A_r & A_{r+1})``."""
    mu = {w: _to_fraction("weight", val) for w, val in weights.items()}
    if any(v < 0 for v in mu.values()):
        raise ValueError("weights must be non-negative")
    if not ordered_selection:
        return Fraction(0)
    sets = [frozenset(hit_events[item]) for item in ordered_selection]
    total = sum((sum((mu[w] for w in s), Fraction(0)) for s in sets), Fraction(0))
    overlap = sum(
        (sum((mu[w] for w in sets[r] & sets[r + 1]), Fraction(0)) for r in range(len(sets) - 1)),
        Fraction(0),
    )
    return total - overlap


def submodular_online_upper_bound(
    weights: Mapping[W, Fraction | int],
    hit_events: Mapping[T, Iterable[W]],
    current_selection: Iterable[T],
    candidates: Iterable[T],
    budget_k: int,
) -> Fraction:
    """Online data-dependent upper bound on ``max_{|S*| <= k} F(S*)`` from marginal gains at ``S``."""
    k = int(budget_k)
    if k < 0:
        raise ValueError(f"budget_k must be non-negative, got {k}")
    mu = {w: _to_fraction("weight", val) for w, val in weights.items()}
    if any(v < 0 for v in mu.values()):
        raise ValueError("weights must be non-negative")
    covered: set[W] = set()
    for item in current_selection:
        covered.update(hit_events[item])
    base = sum((mu[w] for w in covered), Fraction(0))
    gains = sorted(
        (
            sum((mu[w] for w in set(hit_events[c]) - covered), Fraction(0))
            for c in dict.fromkeys(candidates)
        ),
        reverse=True,
    )
    return base + sum(gains[:k], Fraction(0))


def greedy_hit_portfolio(
    weights: Mapping[W, Fraction | int],
    hit_events: Mapping[T, Iterable[W]],
    candidates: Sequence[T],
    budget_k: int,
) -> tuple[list[T], Fraction, Fraction]:
    """Exact greedy monotone-submodular portfolio selector with tight online upper bound.

    Returns ``(selected, hit_prob, online_upper_bound)``, where ``online_upper_bound`` is the
    minimum of the submodular online certificates evaluated across all greedy prefixes ``S_0, ..., S_k``.
    """
    k = int(budget_k)
    if k < 0:
        raise ValueError(f"budget_k must be non-negative, got {k}")
    mu = {w: _to_fraction("weight", val) for w, val in weights.items()}
    if any(v < 0 for v in mu.values()):
        raise ValueError("weights must be non-negative")
    cand_list = list(dict.fromkeys(candidates))
    sets = {c: frozenset(hit_events[c]) for c in cand_list}
    selected: list[T] = []
    covered: set[W] = set()
    current_val = Fraction(0)
    best_upper: Fraction | None = None

    for step in range(min(k, len(cand_list)) + 1):
        gains = [
            (sum((mu[w] for w in sets[c] - covered), Fraction(0)), idx, c)
            for idx, c in enumerate(cand_list)
        ]
        top_gains = sorted((g for g, _, _ in gains), reverse=True)
        cert = current_val + sum(top_gains[:k], Fraction(0))
        if best_upper is None or cert < best_upper:
            best_upper = cert
        if step == min(k, len(cand_list)):
            break
        best_gain, _, best_item = max(gains, key=lambda item: (item[0], -item[1]))
        selected.append(best_item)
        covered.update(sets[best_item])
        current_val += best_gain

    assert best_upper is not None
    return selected, current_val, best_upper


def independent_portfolio_hit(p: Fraction | int | float | str, k: int) -> Fraction:
    """Naive independent benchmark ``1 - (1 - p)^k``."""
    pf, _, ki = _check_prob_corr(p, 0, k)
    return Fraction(1) - (Fraction(1) - pf) ** ki


def exchangeable_portfolio_upper(
    p: Fraction | int | float | str,
    rho: Fraction | int | float | str,
    k: int,
) -> Fraction:
    """Sharp upper envelope ``1 - (1 - p) * (1 - p * (1 - rho))^(k - 1)``."""
    pf, rf, ki = _check_prob_corr(p, rho, k)
    return Fraction(1) - (Fraction(1) - pf) * (Fraction(1) - pf * (Fraction(1) - rf)) ** (ki - 1)


def exchangeable_portfolio_lower(
    p: Fraction | int | float | str,
    rho: Fraction | int | float | str,
    k: int,
) -> Fraction:
    """Sharp lower envelope ``(p / (p + rho * (1 - p))) * (1 - (1 - p)^k * (1 - rho)^k)``."""
    pf, rf, ki = _check_prob_corr(p, rho, k)
    denom = pf + rf * (Fraction(1) - pf)
    return (pf / denom) * (Fraction(1) - (Fraction(1) - pf) ** ki * (Fraction(1) - rf) ** ki)


def exchangeable_asymptotic_floor(
    p: Fraction | int | float | str,
    rho: Fraction | int | float | str,
) -> Fraction:
    """Infinite-portfolio saturation ceiling of the lower envelope: ``p / (p + rho * (1 - p))``."""
    pf, rf, _ = _check_prob_corr(p, rho, 1)
    return pf / (pf + rf * (Fraction(1) - pf))


def exchangeable_upper_witness(
    p: Fraction | int | float | str,
    rho: Fraction | int | float | str,
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    """Exact universal two-point witness ``((w_0, q_0), (w_1, q_1))`` attaining the upper envelope for all ``k >= 1``."""
    pf, rf, _ = _check_prob_corr(p, rho, 1)
    x1 = Fraction(1) - pf * (Fraction(1) - rf)
    w_low = (Fraction(1) - pf) / x1
    w_high = Fraction(1) - w_low
    return ((w_low, pf * (Fraction(1) - rf)), (w_high, Fraction(1)))


def exchangeable_lower_witness(
    p: Fraction | int | float | str,
    rho: Fraction | int | float | str,
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    """Exact universal two-point witness ``((w_0, q_0), (w_1, q_1))`` attaining the lower envelope for all ``k >= 1``."""
    pf, rf, _ = _check_prob_corr(p, rho, 1)
    denom = pf + rf * (Fraction(1) - pf)
    w_zero = (rf * (Fraction(1) - pf)) / denom
    w_pos = Fraction(1) - w_zero
    q_pos = Fraction(1) - (Fraction(1) - pf) * (Fraction(1) - rf)
    return ((w_zero, Fraction(0)), (w_pos, q_pos))


def exchangeable_latent_hit_prob(
    distribution: Sequence[tuple[Fraction | int | float | str, Fraction | int | float | str]],
    k: int,
) -> Fraction:
    """Exact hit probability ``1 - sum_i w_i * (1 - q_i)^k`` of a finite de Finetti latent distribution."""
    ki = int(k)
    if ki < 1:
        raise ValueError(f"k must be at least 1, got {ki}")
    total_w = Fraction(0)
    miss = Fraction(0)
    for w_raw, q_raw in distribution:
        w = _to_fraction("weight", w_raw)
        q = _to_fraction("q", q_raw)
        if w < 0 or not Fraction(0) <= q <= Fraction(1):
            raise ValueError(f"invalid atom (w={w}, q={q})")
        total_w += w
        miss += w * (Fraction(1) - q) ** ki
    if total_w != Fraction(1):
        raise ValueError(f"weights must sum to 1, got {total_w}")
    return Fraction(1) - miss
