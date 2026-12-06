"""Adaptive threshold screening: exact trees and interval-certified bounds.

Companion to ``results/cohort-classification-cost/PROOF.md`` and the Lean module
``formal/Formal/Stats/ThresholdScreening.lean``.

Exact objects (``fractions.Fraction``):

* finite-horizon adaptive decision trees over ``K`` arms and a finite outcome set, with
  expected decision, expected pulls and the exact path distribution (``Leaf`` / ``Node``);
* per-arm error pairs and configuration-wise family-wise correct-decision probabilities of a
  product of single-arm trees (independence across arms is the modelling assumption).

Transcendental quantities (KL divergences, ``symKL``, ``eps*``) are enclosed with
``mpmath.iv`` interval arithmetic, so every comparison returned as ``True`` is rigorous.

The Gaussian constants are stated for the margin class ``|mu_i - tau| >= gap / 2``: the two
environments that stay inside the class and sit on opposite sides of the threshold are at
distance ``gap`` apart, so the per-sample KL is ``gap^2 / (2 sigma^2)``. (The former value
``gap^2 / (8 sigma^2)`` corresponds to an alternative at the threshold, which is outside the
margin class and carries no correctness requirement.)
"""

from __future__ import annotations

import itertools
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import comb

from mpmath import iv

Rational = Fraction | int


def _frac(name: str, x: Rational | str) -> Fraction:
    if isinstance(x, float):
        raise TypeError(f"{name} must be exact (Fraction/int/str), not float")
    return Fraction(x)


def _iv(x: Fraction):
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


# ---------------------------------------------------------------------------
# Binary KL and symKL (interval enclosures)
# ---------------------------------------------------------------------------


def sym_kl_iv(eps: Rational):
    """Interval enclosure of ``symKL(eps) = (1 - 2 eps) ln((1 - eps) / eps)``, ``0 < eps <= 1/2``."""
    e = _frac("eps", eps)
    if not 0 < e <= Fraction(1, 2):
        raise ValueError(f"eps must lie in (0, 1/2], got {e}")
    ie = _iv(e)
    return (1 - 2 * ie) * iv.log((1 - ie) / ie)


def bin_kl_iv(a: Rational, b: Rational):
    """Interval enclosure of ``kl(a || b)`` for ``a in [0, 1]``, ``b in (0, 1)``."""
    af, bf = _frac("a", a), _frac("b", b)
    if not 0 <= af <= 1 or not 0 < bf < 1:
        raise ValueError("need a in [0, 1] and b in (0, 1)")
    out = iv.mpf(0)
    if af > 0:
        out += _iv(af) * iv.log(_iv(af) / _iv(bf))
    if af < 1:
        out += (1 - _iv(af)) * iv.log((1 - _iv(af)) / (1 - _iv(bf)))
    return out


def fin_kl_iv(p: Sequence[Rational], q: Sequence[Rational]):
    """Interval enclosure of ``KL(p || q)`` for finite laws; ``q`` must be strictly positive."""
    pf = [_frac("p", x) for x in p]
    qf = [_frac("q", x) for x in q]
    if len(pf) != len(qf) or sum(pf) != 1 or sum(qf) != 1 or any(x < 0 for x in pf):
        raise ValueError("p and q must be probability vectors of equal length")
    if any(x <= 0 for x in qf):
        raise ValueError("q must be strictly positive")
    out = iv.mpf(0)
    for x, y in zip(pf, qf):
        if x > 0:
            out += _iv(x) * iv.log(_iv(x) / _iv(y))
    return out


def boundary_error_rate_iv(n_designs: int, delta: Rational):
    """Interval enclosure of ``eps*(N, delta) = 1 - (1 - delta)^(1/N)``, ``0 < delta < 1/2``."""
    n = int(n_designs)
    d = _frac("delta", delta)
    if n < 1:
        raise ValueError(f"n_designs must be at least 1, got {n}")
    if not 0 < d < Fraction(1, 2):
        raise ValueError(f"delta must lie in (0, 1/2), got {d}")
    return 1 - iv.exp(iv.log(1 - _iv(d)) / n)


def sym_kl_boundary_iv(n_designs: int, delta: Rational):
    """Interval enclosure of ``symKL(eps*(N, delta))`` (not requiring a rational ``eps*``)."""
    e = boundary_error_rate_iv(n_designs, delta)
    return (1 - 2 * e) * iv.log((1 - e) / e)


# ---------------------------------------------------------------------------
# Adaptive decision trees (exact)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Leaf:
    """Stop and declare ``decision`` (probability of declaring 'above threshold')."""

    decision: Fraction


@dataclass(frozen=True)
class Node:
    """Pull ``arm`` and branch on the observed outcome index."""

    arm: int
    children: tuple["Tree", ...]


Tree = Leaf | Node


def validate_tree(tree: Tree, n_arms: int, n_outcomes: int) -> None:
    """Raise ``ValueError`` unless every leaf decision is in [0, 1] and shapes are right."""
    if isinstance(tree, Leaf):
        if not 0 <= tree.decision <= 1:
            raise ValueError(f"leaf decision {tree.decision} outside [0, 1]")
        return
    if not 0 <= tree.arm < n_arms:
        raise ValueError(f"arm {tree.arm} out of range")
    if len(tree.children) != n_outcomes:
        raise ValueError("a node needs one child per outcome")
    for child in tree.children:
        validate_tree(child, n_arms, n_outcomes)


def _check_env(env: Sequence[Sequence[Fraction]]) -> None:
    for row in env:
        if any(x < 0 for x in row) or sum(row) != 1:
            raise ValueError("each arm law must be a probability vector")


def expected_decision(tree: Tree, env: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact ``E_env[dec]``."""
    if isinstance(tree, Leaf):
        return tree.decision
    row = env[tree.arm]
    return sum(
        (row[w] * expected_decision(c, env) for w, c in enumerate(tree.children)), Fraction(0)
    )


def expected_pulls(tree: Tree, env: Sequence[Sequence[Fraction]], arm: int) -> Fraction:
    """Exact ``E_env[N_arm]``."""
    if isinstance(tree, Leaf):
        return Fraction(0)
    row = env[tree.arm]
    here = Fraction(1) if tree.arm == arm else Fraction(0)
    return here + sum(
        (row[w] * expected_pulls(c, env, arm) for w, c in enumerate(tree.children)), Fraction(0)
    )


def path_distribution(
    tree: Tree, env: Sequence[Sequence[Fraction]]
) -> list[tuple[tuple[tuple[int, int], ...], Fraction, Fraction]]:
    """All leaves as ``(history, probability under env, decision)``; a history is ``((arm, outcome), ...)``."""
    out: list[tuple[tuple[tuple[int, int], ...], Fraction, Fraction]] = []

    def go(t: Tree, hist: tuple[tuple[int, int], ...], pr: Fraction) -> None:
        if isinstance(t, Leaf):
            out.append((hist, pr, t.decision))
            return
        for w, c in enumerate(t.children):
            go(c, hist + ((t.arm, w),), pr * env[t.arm][w])

    go(tree, (), Fraction(1))
    return out


def trajectory_kl_iv(
    tree: Tree, env: Sequence[Sequence[Fraction]], env2: Sequence[Sequence[Fraction]]
):
    """Interval enclosure of the KL between the full history laws under ``env`` and ``env2``.

    Computed from the explicit path distributions (independent of the per-arm decomposition).
    """
    _check_env(env)
    _check_env(env2)
    if any(x <= 0 for row in env2 for x in row):
        raise ValueError("env2 must be strictly positive")
    p1 = {h: pr for h, pr, _ in path_distribution(tree, env)}
    p2 = {h: pr for h, pr, _ in path_distribution(tree, env2)}
    out = iv.mpf(0)
    for h, pr in p1.items():
        if pr > 0:
            out += _iv(pr) * iv.log(_iv(pr) / _iv(p2[h]))
    return out


def decomposition_rhs_iv(
    tree: Tree, env: Sequence[Sequence[Fraction]], env2: Sequence[Sequence[Fraction]]
):
    """Interval enclosure of ``sum_a E_env[N_a] KL(env_a || env2_a)``."""
    out = iv.mpf(0)
    for a in range(len(env)):
        out += _iv(expected_pulls(tree, env, a)) * fin_kl_iv(env[a], env2[a])
    return out


def enumerate_trees(
    n_arms: int, n_outcomes: int, depth: int, leaf_values: Sequence[Fraction]
) -> list[Tree]:
    """All trees of depth at most ``depth`` with the given leaf decisions (brute-force oracle)."""
    trees: list[Tree] = [Leaf(v) for v in leaf_values]
    for _ in range(depth):
        prev = list(trees)
        new: list[Tree] = list(trees)

        for arm in range(n_arms):
            for kids in itertools.product(prev, repeat=n_outcomes):
                new.append(Node(arm, tuple(kids)))
        trees = new
    # de-duplicate (Leaf lists repeat across levels)
    return list(dict.fromkeys(trees))


# ---------------------------------------------------------------------------
# Product-separable (independent single-arm) protocols
# ---------------------------------------------------------------------------


def arm_error_rate(tree: Tree, null: Sequence[Fraction], alt: Sequence[Fraction]) -> Fraction:
    """``max(E_null[dec], 1 - E_alt[dec])`` for a single-arm tree (arm index 0)."""
    e0 = expected_decision(tree, [null])
    e1 = expected_decision(tree, [alt])
    return max(e0, 1 - e1)


def family_correct_probability(
    trees: Sequence[Tree],
    nulls: Sequence[Sequence[Fraction]],
    alts: Sequence[Sequence[Fraction]],
    config: Sequence[bool],
) -> Fraction:
    """Product over arms of the correct-decision probability in configuration ``config``.

    ``config[i]`` True means arm ``i`` follows ``alts[i]`` (correct decision = declare above).
    The product is the independence modelling assumption of product-separable protocols.
    """
    out = Fraction(1)
    for t, n0, n1, c in zip(trees, nulls, alts, config):
        out *= expected_decision(t, [n1]) if c else 1 - expected_decision(t, [n0])
    return out


def worst_family_correct_probability(
    trees: Sequence[Tree],
    nulls: Sequence[Sequence[Fraction]],
    alts: Sequence[Sequence[Fraction]],
) -> Fraction:
    """Minimum over all ``2^N`` configurations of :func:`family_correct_probability`."""

    return min(
        family_correct_probability(trees, nulls, alts, cfg)
        for cfg in itertools.product((False, True), repeat=len(trees))
    )


def total_cost_all_null(trees: Sequence[Tree], nulls: Sequence[Sequence[Fraction]]) -> Fraction:
    """``sum_i E_{null_i}[N_i]`` for single-arm trees (all arms on the null side)."""
    return sum((expected_pulls(t, [n], 0) for t, n in zip(trees, nulls)), Fraction(0))


def product_separable_cost_lower_iv(n_designs: int, delta: Rational, d: Rational):
    """Interval enclosure of ``(N / d) symKL(eps*(N, delta))`` (Lean: ``product_separable_cost_lower``)."""
    dd = _frac("d", d)
    if dd <= 0:
        raise ValueError("d must be positive")
    return iv.mpf(int(n_designs)) / _iv(dd) * sym_kl_boundary_iv(n_designs, delta)


# ---------------------------------------------------------------------------
# Gaussian margin class constants
# ---------------------------------------------------------------------------


def gaussian_boundary_kl(sigma: Rational, gap: Rational) -> Fraction:
    """Per-sample KL between means ``tau - gap/2`` and ``tau + gap/2``: ``gap^2 / (2 sigma^2)``."""
    s, g = _frac("sigma", sigma), _frac("gap", gap)
    if s <= 0 or g <= 0:
        raise ValueError("sigma and gap must be positive")
    return g * g / (2 * s * s)


def equal_allocation_per_arm(n_designs: int, delta: Rational, sigma: Rational, gap: Rational):
    """Interval enclosure of ``(8 sigma^2 / gap^2) ln(N / delta)`` (union bound under the assumed tail)."""
    s, g, d = _frac("sigma", sigma), _frac("gap", gap), _frac("delta", delta)
    if int(n_designs) < 1 or s <= 0 or g <= 0 or not 0 < d < Fraction(1, 2):
        raise ValueError("need N >= 1, sigma, gap > 0 and 0 < delta < 1/2")
    return _iv(8 * s * s / (g * g)) * iv.log(iv.mpf(int(n_designs)) / _iv(d))


def cost_ratio_iv(n_designs: int, delta: Rational, sigma: Rational, gap: Rational):
    """Interval enclosure of (equal-allocation total cost) / (KL lower bound with the Gaussian
    boundary KL ``gap^2 / (2 sigma^2)``). Tends to 4, not 1, as ``N / delta -> infinity``."""
    n = int(n_designs)
    upper = n * equal_allocation_per_arm(n, delta, sigma, gap)
    lower = product_separable_cost_lower_iv(n, delta, gaussian_boundary_kl(sigma, gap))
    return upper / lower


def hoeffding_bernoulli_tail_exact(n: int, p: Fraction, threshold_count: int) -> Fraction:
    """Exact ``P(Bin(n, p) <= threshold_count)`` (independent oracle for the sub-Gaussian tail)."""
    if n < 1 or not 0 <= p <= 1:
        raise ValueError("need n >= 1 and p in [0, 1]")

    return sum(
        (
            Fraction(comb(n, k)) * p**k * (1 - p) ** (n - k)
            for k in range(0, min(threshold_count, n) + 1)
        ),
        Fraction(0),
    )


def subgaussian_tail_bound_iv(n: int, gap: Rational, sigma: Rational):
    """Interval enclosure of ``exp(-n gap^2 / (8 sigma^2))``."""
    g, s = _frac("gap", gap), _frac("sigma", sigma)
    return iv.exp(-iv.mpf(n) * _iv(g * g / (8 * s * s)))


def tree_from_mapping(spec: Mapping) -> Tree:  # pragma: no cover - convenience only
    """Build a tree from nested dicts ``{"decision": x}`` / ``{"arm": a, "children": [...]}``."""
    if "decision" in spec:
        return Leaf(Fraction(spec["decision"]))
    return Node(int(spec["arm"]), tuple(tree_from_mapping(c) for c in spec["children"]))
