"""Exact checks for e-LOND when one sample is reused by an adaptive analyst.

Setting: a panel S of N = 2^n equally likely outcomes is queried K times. Query t is a
candidate whose e-variable e_u(S) depends only on the transcript u of earlier commit bits (the
analyst sees one bit per query). A candidate is null when its e-variable has mean at most 1;
then it can commit (e >= 1 / level) on at most floor(level * N) outcomes. Candidates that are not
null may commit on any set.

Contents:

* `worst_case_fdr`: the exact worst-case FDR over all analysts and all valid e-variables for a
  single panel, by dynamic programming over (query, commits, null commits, cell size).
* `extract_attack` / `replay_attack`: an optimal analyst turned into explicit commit sets and
  replayed outcome by outcome with an independent e-LOND simulation.
* `universal_weight`, `tree_weight_sum`: the transcript-discount weights of the PROOF and the
  exact total weight over the transcript tree.
* `fresh_panel_attack_fdr` / `fresh_panel_bruteforce_fdr`: an explicit analyst against the rule
  "retire the panel at its first commit, continue on a fresh independent panel", in closed form
  and by enumeration of every outcome of every panel.

All arithmetic is exact (`int` and `fractions.Fraction`).
"""

from __future__ import annotations

import itertools
from collections.abc import Callable
from fractions import Fraction
from math import comb, floor, lcm

Weight = Callable[[int, int], Fraction]
Gamma = Callable[[int], Fraction]


def _as_fraction(x: int | Fraction, name: str) -> Fraction:
    if isinstance(x, bool) or not isinstance(x, int | Fraction):
        raise TypeError(f"{name} must be an int or Fraction, got {type(x).__name__}")
    return Fraction(x)


def _check_alpha(alpha: int | Fraction) -> Fraction:
    a = _as_fraction(alpha, "alpha")
    if not 0 < a < 1:
        raise ValueError("alpha must satisfy 0 < alpha < 1")
    return a


def _check_int(x: int, name: str, minimum: int) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError(f"{name} must be an int, got {type(x).__name__}")
    if x < minimum:
        raise ValueError(f"{name} must be at least {minimum}")
    return x


def _one_weight(t: int, r: int) -> Fraction:
    return Fraction(1)


def level(
    alpha: int | Fraction, gamma_t: int | Fraction, commits: int, weight: int | Fraction = 1
) -> Fraction:
    """Level min(1, alpha (R + 1) gamma_t weight) of a decision made after R earlier commits."""
    a = _check_alpha(alpha)
    g = _as_fraction(gamma_t, "gamma_t")
    w = _as_fraction(weight, "weight")
    if g < 0 or w < 0:
        raise ValueError("gamma_t and weight must be nonnegative")
    r = _check_int(commits, "commits", 0)
    return min(Fraction(1), a * (r + 1) * g * w)


def universal_weight(earlier_queries: int, commits: int) -> Fraction:
    """w(r) / C(d, r) with w(r) = 1 / ((r + 1)(r + 2)): d earlier queries, r of them commits.

    Summed over every transcript of length d this is sum_{r<=d} w(r) <= 1.
    """
    d = _check_int(earlier_queries, "earlier_queries", 0)
    r = _check_int(commits, "commits", 0)
    if r > d:
        raise ValueError("commits cannot exceed earlier_queries")
    return Fraction(1, (r + 1) * (r + 2) * comb(d, r))


def capped_weight(max_commits: int) -> Weight:
    """Weight 1 / sum_{i<m} C(d, i) for transcripts with fewer than m commits (panel retired at m)."""
    m = _check_int(max_commits, "max_commits", 1)

    def weight(t: int, r: int) -> Fraction:
        if r >= m:
            return Fraction(0)
        return Fraction(1, sum(comb(t - 1, i) for i in range(m)))

    return weight


def universal_tree_weight(t: int, r: int) -> Fraction:
    """`universal_weight` in the (t, r) form used by the dynamic program (t is 1-based)."""
    return universal_weight(t - 1, r)


def tree_weight_sum(gamma: Gamma, horizon: int, weight: Weight = _one_weight) -> Fraction:
    """Exact sum over all transcripts u of length t - 1 < horizon of gamma_t * weight(t, r(u)).

    Theorem 1 bounds the FDR by alpha times this number. It is at most sum_t gamma_t for the
    universal weight and for `capped_weight`, and it grows like 2^(t-1) for the unit weight.
    """
    k = _check_int(horizon, "horizon", 1)
    total = Fraction(0)
    for t in range(1, k + 1):
        g = _as_fraction(gamma(t), "gamma(t)")
        total += g * sum(comb(t - 1, r) * weight(t, r) for r in range(t))
    return total


def harmonic_gamma(t: int) -> Fraction:
    """gamma_t = 1 / (t (t + 1)), summing to 1 over t >= 1."""
    return Fraction(1, t * (t + 1))


# ---------------------------------------------------------------------------------------------
# Exact worst case for one reused panel
# ---------------------------------------------------------------------------------------------


def _dp(
    n: int,
    horizon: int,
    alpha: Fraction,
    gamma: Gamma,
    weight: Weight,
    max_commits: int | None,
    keep_policy: bool,
):
    big_n = 2**n
    scale = lcm(*range(1, horizon + 2))

    def terminal(r: int, v: int) -> list[int]:
        pay = 0 if r == 0 else v * (scale // r)
        return [c * pay for c in range(big_n + 1)]

    nxt = {(r, v): terminal(r, v) for r in range(horizon + 2) for v in range(r + 1)}
    policy: dict[tuple[int, int, int], tuple[list[bool], list[int], list[int]]] = {}
    for t in range(horizon, 0, -1):
        cur: dict[tuple[int, int], list[int]] = {}
        for r in range(t):
            for v in range(r + 1):
                if max_commits is not None and r >= max_commits:
                    cur[(r, v)] = terminal(r, v)
                    continue
                a = min(
                    Fraction(1),
                    alpha
                    * (r + 1)
                    * _as_fraction(gamma(t), "gamma(t)")
                    * _as_fraction(weight(t, r), "weight"),
                )
                cap_null = floor(a * big_n)
                cap_any = big_n if a > 0 else 0
                f0 = nxt[(r, v)]
                f_null = nxt[(r + 1, v + 1)]
                f_true = nxt[(r + 1, v)]
                row = list(f0)
                use_null = [False] * (big_n + 1)
                arg_null = [0] * (big_n + 1)
                arg_any = [0] * (big_n + 1)
                for c in range(1, big_n + 1):
                    best_n = f0[c]
                    best_a = f0[c]
                    an = aa = 0
                    for k in range(1, min(c, cap_null) + 1):
                        val = f_null[k] + f0[c - k]
                        if val > best_n:
                            best_n, an = val, k
                    for k in range(1, min(c, cap_any) + 1):
                        val = f_true[k] + f0[c - k]
                        if val > best_a:
                            best_a, aa = val, k
                    if best_n >= best_a:
                        row[c], use_null[c] = best_n, True
                    else:
                        row[c] = best_a
                    arg_null[c], arg_any[c] = an, aa
                cur[(r, v)] = row
                if keep_policy:
                    policy[(t, r, v)] = (use_null, arg_null, arg_any)
        for r in range(t, horizon + 1):
            for v in range(r + 1):
                cur[(r, v)] = nxt[(r, v)]
        nxt = cur
    value = Fraction(nxt[(0, 0)][big_n], scale * big_n)
    return value, policy


def worst_case_fdr(
    n: int,
    horizon: int,
    alpha: int | Fraction,
    gamma: Gamma = harmonic_gamma,
    weight: Weight = _one_weight,
    max_commits: int | None = None,
) -> Fraction:
    """Exact supremum of FDR over analysts and valid e-variables for one panel of 2^n outcomes.

    Level at a node with t - 1 earlier queries and r earlier commits:
    min(1, alpha (r + 1) gamma(t) weight(t, r)). With `max_commits = m` the panel is retired
    at its m-th commit (no query is made at a node with r >= m).
    """
    k = _check_int(horizon, "horizon", 1)
    nn = _check_int(n, "n", 0)
    if max_commits is not None:
        _check_int(max_commits, "max_commits", 1)
    value, _ = _dp(nn, k, _check_alpha(alpha), gamma, weight, max_commits, False)
    return value


# ---------------------------------------------------------------------------------------------
# The explicit attack on one reused panel
# ---------------------------------------------------------------------------------------------


def extract_attack(n: int, horizon: int, alpha: int | Fraction, gamma: Gamma = harmonic_gamma):
    """Optimal analyst for plain e-LOND as explicit node data.

    Returns (value, nodes). `nodes` maps a transcript (tuple of 0/1) to (commit_set, is_null)
    where `commit_set` is a frozenset of outcomes in {0, ..., 2^n - 1}.
    """
    a = _check_alpha(alpha)
    k = _check_int(horizon, "horizon", 1)
    big_n = 2 ** _check_int(n, "n", 0)
    value, policy = _dp(n, k, a, gamma, _one_weight, None, True)
    nodes: dict[tuple[int, ...], tuple[frozenset[int], bool]] = {}

    def build(t: int, r: int, v: int, pts: list[int], node: tuple[int, ...]) -> None:
        if t > k or not pts:
            return
        use_null, arg_null, arg_any = policy[(t, r, v)]
        size = len(pts)
        is_null = use_null[size]
        c = arg_null[size] if is_null else arg_any[size]
        commit, rest = pts[:c], pts[c:]
        nodes[node] = (frozenset(commit), is_null)
        build(t + 1, r + 1, v + (1 if is_null else 0), commit, node + (1,))
        build(t + 1, r, v, rest, node + (0,))

    build(1, 0, 0, list(range(big_n)), ())
    return value, nodes


def replay_attack(n, horizon, alpha, nodes, gamma: Gamma = harmonic_gamma) -> dict:
    """Replay an analyst outcome by outcome with an independent exact e-LOND simulation.

    The e-variable of a null node is N/|A| on its commit set A (mean exactly 1); a node that is
    not null gets e = 1 / level on A. A decision commits iff e >= 1 / level. Returns the exact
    FDR, the node counts and whether every null node respects |A| <= level * N.
    """
    a = _check_alpha(alpha)
    k = _check_int(horizon, "horizon", 1)
    big_n = 2**n

    def lvl(t: int, r: int) -> Fraction:
        return min(Fraction(1), a * (r + 1) * gamma(t))

    total = Fraction(0)
    for s in range(big_n):
        node: tuple[int, ...] = ()
        r = v = 0
        for t in range(1, k + 1):
            if node not in nodes:
                break
            commit_set, is_null = nodes[node]
            lv = lvl(t, r)
            if s in commit_set:
                e = Fraction(big_n, len(commit_set)) if is_null else 1 / lv
            else:
                e = Fraction(0)
            committed = lv > 0 and e >= 1 / lv
            if committed:
                r += 1
                v += 1 if is_null else 0
            node += (1 if committed else 0,)
        if r:
            total += Fraction(v, r)
    null_ok = True
    for u, (commit_set, is_null) in nodes.items():
        if is_null and Fraction(len(commit_set), big_n) > lvl(len(u) + 1, sum(u)):
            null_ok = False
    return {
        "fdr": total / big_n,
        "nodes": len(nodes),
        "null_nodes": sum(1 for _, nd in nodes.values() if nd),
        "null_nodes_valid": null_ok,
    }


# ---------------------------------------------------------------------------------------------
# Fresh panels: retiring a panel at its first commit does not by itself restore validity
# ---------------------------------------------------------------------------------------------

Level = Callable[[int, int, int, int], Fraction]


def plain_level(alpha: int | Fraction, gamma: Gamma = harmonic_gamma) -> Level:
    """Plain e-LOND: level(R, t, j, d) = min(1, alpha (R + 1) gamma(t))."""
    a = _check_alpha(alpha)

    def lvl(commits: int, t: int, panel: int, depth: int) -> Fraction:
        return min(Fraction(1), a * (commits + 1) * gamma(t))

    return lvl


def budgeted_level(
    alpha: int | Fraction,
    panel_budget: Callable[[int], Fraction],
    gamma: Gamma = harmonic_gamma,
) -> Level:
    """Per-panel budget: level(R, t, j, d) = min(1, alpha (R + 1) c_j gamma(d)) on the first
    commit-free path of panel j (d is the 1-based query index within the panel)."""
    a = _check_alpha(alpha)

    def lvl(commits: int, t: int, panel: int, depth: int) -> Fraction:
        return min(Fraction(1), a * (commits + 1) * panel_budget(panel) * gamma(depth))

    return lvl


def _attack_masses(n: int, horizon: int, level_fn: Level) -> list[list[int]]:
    """masses[j-1][i] = size of the leftover block B_{j, t} for t = j + 1 + i, panel j."""
    big_n = 2**n
    masses = []
    for j in range(1, horizon + 1):
        if level_fn(j - 1, j, j, 1) <= 0:
            raise ValueError("the level of the first query of a panel must be positive")
        row = [floor(level_fn(j - 1, t, j, t - j + 1) * big_n) for t in range(j + 1, horizon + 1)]
        # leftover blocks must fit inside the panel
        budget = big_n
        capped = []
        for m in row:
            m = min(m, budget)
            capped.append(m)
            budget -= m
        masses.append(capped)
    return masses


def fresh_panel_attack_fdr(
    n: int, horizon: int, alpha: int | Fraction, level_fn: Level | None = None
) -> Fraction:
    """Exact FDR of an explicit analyst when each panel is retired at its first commit.

    Panels are independent with 2^n outcomes. Panel j is first queried at time j with a candidate
    that commits on all but m_j outcomes (a genuine improvement). On a no-commit the analyst
    knows the outcome lies in the m_j left-over points and, at each later time t, proposes a
    null candidate committing on a block B_{j,t} of the left-over points of size at most
    level * N; once one of them commits the analyst stops. In closed form
    FDR = sum_j rho_j sum_t (|B_{j,t}| / N) / j with rho_j = prod_{i<j} (1 - m_i / N).
    """
    lvl = plain_level(alpha) if level_fn is None else level_fn
    big_n = 2 ** _check_int(n, "n", 0)
    masses = _attack_masses(n, _check_int(horizon, "horizon", 1), lvl)
    reach = Fraction(1)
    total = Fraction(0)
    for j, row in enumerate(masses, start=1):
        m_j = sum(row)
        total += reach * Fraction(m_j, big_n) / j
        reach *= 1 - Fraction(m_j, big_n)
    return total


def fresh_panel_bruteforce_fdr(
    n: int, horizon: int, alpha: int | Fraction, level_fn: Level | None = None
) -> Fraction:
    """The same analyst, run against an e-LOND simulation on every outcome of every panel.

    Enumerates 2^(n * horizon) outcomes, so only tiny n and horizon are feasible. Levels and
    commit decisions come from the simulated controller state, not from the closed form.
    """
    lvl = plain_level(alpha) if level_fn is None else level_fn
    big_n = 2**n
    masses = _attack_masses(n, horizon, lvl)
    blocks: list[dict[int, range]] = []
    for j, row in enumerate(masses, start=1):
        start = 0
        per: dict[int, range] = {}
        for i, m in enumerate(row):
            per[j + 1 + i] = range(start, start + m)
            start += m
        blocks.append(per)
    left = [sum(row) for row in masses]
    total = Fraction(0)
    count = 0
    for outcome in itertools.product(range(big_n), repeat=horizon):
        count += 1
        r = v = 0
        panel = 1
        stopped = False
        leftover_from: int | None = None
        for t in range(1, horizon + 1):
            s = outcome[panel - 1]
            depth = t - panel + 1
            lv = lvl(r, t, panel, depth)
            if stopped:
                continue
            if leftover_from is None:
                is_null = False
                commit_set = range(left[panel - 1], big_n)
            else:
                is_null = True
                commit_set = blocks[panel - 1].get(t, range(0))
            if s in commit_set:
                e = Fraction(big_n, len(commit_set)) if is_null else 1 / lv
            else:
                e = Fraction(0)
            committed = lv > 0 and e >= 1 / lv
            if committed:
                r += 1
                v += 1 if is_null else 0
                if is_null:
                    stopped = True
                else:
                    panel += 1
            elif leftover_from is None:
                leftover_from = t
        if r:
            total += Fraction(v, r)
    return total / count
