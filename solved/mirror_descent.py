"""Bregman identity, Hoeffding MGF, Hedge regret, and greedy on submodular set functions."""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations
from typing import Callable, Sequence


def bregman_divergence(
    psi: Callable[[Sequence[Fraction]], Fraction],
    grad: Callable[[Sequence[Fraction]], Sequence[Fraction]],
    x: Sequence[Fraction],
    y: Sequence[Fraction],
) -> Fraction:
    """Exact Bregman divergence D_psi(x, y) = psi(x) - psi(y) - <grad(y), x - y>."""
    if len(x) != len(y):
        raise ValueError("x and y must have equal dimension")
    gy = grad(y)
    inner = sum(g * (xi - yi) for g, xi, yi in zip(gy, x, y, strict=True))
    return psi(x) - psi(y) - inner


def hoeffding_log_mgf(probs: Sequence[float], values: Sequence[float], s: float) -> float:
    """Compute exact log MGF ln(sum_i p_i exp(s (x_i - mu))) for x_i in [0, 1]."""
    if not probs or len(probs) != len(values):
        raise ValueError("probs and values must be non-empty of equal length")
    if any(p < 0.0 for p in probs) or abs(sum(probs) - 1.0) > 1e-12:
        raise ValueError("probs must form a probability distribution")
    if any(x < 0.0 or x > 1.0 for x in values):
        raise ValueError("values must lie in [0, 1]")
    mu = sum(p * x for p, x in zip(probs, values, strict=True))
    return math.log(sum(p * math.exp(s * (x - mu)) for p, x in zip(probs, values, strict=True)))


def hedge_run(losses: Sequence[Sequence[float]], eta: float) -> dict[str, float]:
    """Run exact exponential weights (Hedge) and compare regret against the ln K/eta + eta T/8 bound (Cesa-Bianchi-Lugosi 2006, Thm 2.2)."""
    if eta <= 0.0:
        raise ValueError("eta must be positive")
    if not losses or not losses[0]:
        raise ValueError("losses must be non-empty")
    k = len(losses[0])
    if any(len(row) != k for row in losses):
        raise ValueError("all rounds must have the same number of experts")
    for row in losses:
        if any(v < 0.0 or v > 1.0 for v in row):
            raise ValueError("all losses must lie in [0, 1]")
    cum_loss = [0.0] * k
    alg_loss = 0.0
    for row in losses:
        weights = [math.exp(-eta * L) for L in cum_loss]
        z = sum(weights)
        probs = [w / z for w in weights]
        alg_loss += sum(p * v for p, v in zip(probs, row, strict=True))
        for i in range(k):
            cum_loss[i] += row[i]
    best_expert = min(cum_loss)
    regret = alg_loss - best_expert
    bound = math.log(k) / eta + (eta * len(losses)) / 8.0
    return {
        "alg_loss": alg_loss,
        "best_expert_loss": best_expert,
        "regret": regret,
        "bound": bound,
    }


def kl_mirror_update(
    prior: Sequence[float], grad: Sequence[float], eta: float
) -> tuple[list[float], float]:
    """Return exact Gibbs mirror-descent minimizer p* and minimum objective -(1/eta) ln Z."""
    if eta <= 0.0 or not prior or len(prior) != len(grad):
        raise ValueError("eta must be positive and prior/grad non-empty of equal length")
    if any(q <= 0.0 for q in prior):
        raise ValueError("prior entries must be strictly positive")
    unnorm = [q * math.exp(-eta * g) for q, g in zip(prior, grad, strict=True)]
    z = sum(unnorm)
    p_star = [u / z for u in unnorm]
    return p_star, -(1.0 / eta) * math.log(z)


def curvature_greedy_ratios(k: int, curvature: Fraction) -> tuple[Fraction, float]:
    """Return exact finite-k Conforti-Cornuejols ratio and continuous (1 - e^-c)/c limit."""
    if k <= 0:
        raise ValueError("k must be positive")
    if curvature <= 0 or curvature > 1:
        raise ValueError("curvature must lie in (0, 1]")
    finite_ratio = (1 - (1 - curvature / k) ** k) / curvature
    c_float = float(curvature)
    continuous_ratio = (1.0 - math.exp(-c_float)) / c_float
    return finite_ratio, continuous_ratio


SetFunction = Callable[[frozenset[int]], Fraction]


def coverage_function(
    covers: Sequence[frozenset[int]], weights: dict[int, Fraction]
) -> SetFunction:
    """Weighted coverage f(S) = total weight of the union of covers[i], i in S (monotone submodular)."""
    if any(w < 0 for w in weights.values()):
        raise ValueError("weights must be non-negative")
    if any(u not in weights for c in covers for u in c):
        raise ValueError("every covered item needs a weight")

    def f(subset: frozenset[int]) -> Fraction:
        covered: set[int] = set()
        for i in subset:
            covered |= covers[i]
        return sum((weights[u] for u in covered), Fraction(0))

    return f


def total_curvature(f: SetFunction, ground: int) -> Fraction:
    """c = 1 - min_j (f(V) - f(V - j)) / f({j}) over j with f({j}) > 0 (0 if none)."""
    full = frozenset(range(ground))
    ratios = [
        (f(full) - f(full - {j})) / f(frozenset({j}))
        for j in range(ground)
        if f(frozenset({j})) > 0
    ]
    return 1 - min(ratios) if ratios else Fraction(0)


def greedy_trajectories(f: SetFunction, ground: int, k: int) -> list[list[frozenset[int]]]:
    """All greedy trajectories G_0 < ... < G_k, resolving every tie in every possible way."""
    if k < 1 or k > ground:
        raise ValueError("need 1 <= k <= ground")
    out: list[list[frozenset[int]]] = []

    def extend(path: list[frozenset[int]]) -> None:
        if len(path) == k + 1:
            out.append(path)
            return
        cur = path[-1]
        rest = [j for j in range(ground) if j not in cur]
        best = max(f(cur | {j}) for j in rest)
        for j in rest:
            if f(cur | {j}) == best:
                extend([*path, cur | {j}])

    extend([frozenset()])
    return out


def best_subsets(f: SetFunction, ground: int, k: int) -> list[frozenset[int]]:
    """All subsets of size at most k (brute force)."""
    return [frozenset(c) for size in range(k + 1) for c in combinations(range(ground), size)]
