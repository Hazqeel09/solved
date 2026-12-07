"""Certified bounds on the continuum worst case of plain e-LOND on one reused panel.

Problem (PROOF.md, "Continuum worst case"): an atomless probability space, an adaptive analyst
with one-bit feedback, nonnegative e-variables that have mean at most 1 at null nodes, and plain
e-LOND levels `a(t, r) = min(1, alpha (r + 1) gamma_t)` for the query `t` made after `r` commits.
Only the masses of the cells matter, so the worst-case FDR `W_K` is the value of a mass-flow
problem: a cell of mass `x` at node `(t, r, v)` commits a part `c` (at most `a(t, r)` at a null
node, at most `x` at any node) which goes to `(t + 1, r + 1, v + [null])`; the rest goes to
`(t + 1, r, v)`; the payoff of a mass `x` at the end is `x v / max(r, 1)`.

This module computes the grid problems with `N` atoms of mass `1 / N`:

* `mode = "floor"`: null caps `floor(a N)`.  This is the exact worst case for `N` equally likely
  outcomes, so it is a lower bound on `W_K` (the atoms can be grouped into an atomless space).
* `mode = "ceil"`: null caps `ceil(a N)`.  It is an upper bound on `W_K` (rounding argument,
  Lean: `Formal.Stats.ELONDReuse.Continuum.ceil_bound`).

Both are exact (`int` and `Fraction`); irrational levels are bracketed by rationals
(`gamma_lo <= gamma <= gamma_hi`), which only moves the caps in the safe direction.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from itertools import islice
from math import ceil, floor, isqrt, lcm

Gamma = Callable[[int], Fraction]
Level = Callable[[int, int], Fraction]

ARAH_CONSTANT = Fraction(382793, 1000000)
_SQRT_SCALE = 10**15


def _check_int(x: int, name: str, minimum: int) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError(f"{name} must be an int, got {type(x).__name__}")
    if x < minimum:
        raise ValueError(f"{name} must be at least {minimum}")
    return x


def _check_alpha(alpha: int | Fraction) -> Fraction:
    if isinstance(alpha, bool) or not isinstance(alpha, int | Fraction):
        raise TypeError(f"alpha must be an int or Fraction, got {type(alpha).__name__}")
    a = Fraction(alpha)
    if not 0 < a < 1:
        raise ValueError("alpha must satisfy 0 < alpha < 1")
    return a


def harmonic_gamma(t: int) -> Fraction:
    """gamma_t = 1 / (t (t + 1))."""
    return Fraction(1, t * (t + 1))


def sqrt_bracket(t: int) -> tuple[Fraction, Fraction]:
    """Rationals lo <= sqrt(t) <= hi with hi - lo = 1e-15 (exact when t is a square)."""
    _check_int(t, "t", 1)
    root = isqrt(t * _SQRT_SCALE**2)
    lo = Fraction(root, _SQRT_SCALE)
    hi = lo if root * root == t * _SQRT_SCALE**2 else Fraction(root + 1, _SQRT_SCALE)
    return lo, hi


def arah_gamma_bounds(t: int) -> tuple[Fraction, Fraction]:
    """Rationals with gamma_lo <= 0.382793 / t^1.5 <= gamma_hi (outward rounding)."""
    lo_root, hi_root = sqrt_bracket(t)
    return ARAH_CONSTANT / (t * hi_root), ARAH_CONSTANT / (t * lo_root)


def arah_gamma_lo(t: int) -> Fraction:
    return arah_gamma_bounds(t)[0]


def arah_gamma_hi(t: int) -> Fraction:
    return arah_gamma_bounds(t)[1]


def plain_levels(alpha: int | Fraction, gamma: Gamma) -> Level:
    """a(t, r) = min(1, alpha (r + 1) gamma(t)); `t` is the 1-based query index."""
    a = _check_alpha(alpha)

    def lvl(t: int, r: int) -> Fraction:
        g = Fraction(gamma(t))
        if g < 0:
            raise ValueError("gamma must be nonnegative")
        return min(Fraction(1), a * (r + 1) * g)

    return lvl


def caps(level: Level, n_atoms: int, horizon: int, mode: str) -> dict[tuple[int, int], int]:
    """Null caps floor(a N) (mode 'floor') or ceil(a N) (mode 'ceil') for t <= horizon."""
    if mode not in ("floor", "ceil"):
        raise ValueError("mode must be 'floor' or 'ceil'")
    rnd = floor if mode == "floor" else ceil
    out = {}
    for t in range(1, horizon + 1):
        for r in range(t):
            out[(t, r)] = rnd(level(t, r) * n_atoms)
    return out


Row = list[int]


def _conv_into(new: Row, f_commit: Row, f_rest: Row, cap: int) -> list[int]:
    """In place: new[c] = max(new[c], f_commit[k] + f_rest[c - k]) for 1 <= k <= min(c, cap).

    Returns the argmax size per cell (0 means keep `new[c]`); only the values matter for callers
    that do not extract a policy, so the argmax list is built by `_conv_with_arg` instead.
    """
    n = len(new) - 1
    for k in range(1, min(cap, n) + 1):
        add = f_commit[k]
        new[k:] = map(max, new[k:], [x + add for x in islice(f_rest, n + 1 - k)])
    return []


def _conv_with_arg(new: Row, arg: list[int], f_commit: Row, f_rest: Row, cap: int) -> None:
    n = len(new) - 1
    for k in range(1, min(cap, n) + 1):
        add = f_commit[k]
        for c in range(k, n + 1):
            val = add + f_rest[c - k]
            if val > new[c]:
                new[c] = val
                arg[c] = k


def grid_bellman(
    n_atoms: int,
    horizon: int,
    null_caps: dict[tuple[int, int], int],
    keep_policy: bool = False,
):
    """Exact Bellman tables of the grid problem with `n_atoms` atoms and the given null caps.

    A node `(t, r, v)` (query `t`, `r` commits, `v` null commits) with a cell of `c` atoms commits
    `k` atoms: at a null node `k <= min(c, null_caps[t, r])` and the committed atoms continue at
    `(t + 1, r + 1, v + 1)`; at a node that is not null `k <= c` and they continue at
    `(t + 1, r + 1, v)`; the others continue at `(t + 1, r, v)`.  The payoff of `c` atoms at the end
    is `c v / max(r, 1)`, scaled by `L = lcm(1..K)`.

    Returns `(top, scale, table, policy)`: `top = table[1, 0, 0][N]`, so the worst case is
    `Fraction(top, scale * N)`.  `table[t, r, v]` is the list over `c = 0..N`; `policy[t, r, v][c]`
    is `(is_null, k)` when `keep_policy`.
    """
    n = _check_int(n_atoms, "n_atoms", 1)
    k_max = _check_int(horizon, "horizon", 1)
    scale = lcm(*range(1, k_max + 1))
    table: dict[tuple[int, int, int], Row] = {}
    policy: dict[tuple[int, int, int], list[tuple[bool, int]]] = {}
    for r in range(k_max + 1):
        for v in range(r + 1):
            pay = 0 if r == 0 else v * (scale // r)
            table[(k_max + 1, r, v)] = [c * pay for c in range(n + 1)]
    for t in range(k_max, 0, -1):
        for r in range(t):
            cap_null = null_caps[(t, r)]
            for v in range(r + 1):
                f0 = table[(t + 1, r, v)]
                f_null = table[(t + 1, r + 1, v + 1)]
                f_any = table[(t + 1, r + 1, v)]
                if keep_policy:
                    best_n, best_a = f0[:], f0[:]
                    arg_n, arg_a = [0] * (n + 1), [0] * (n + 1)
                    _conv_with_arg(best_n, arg_n, f_null, f0, cap_null)
                    _conv_with_arg(best_a, arg_a, f_any, f0, n)
                    row = [max(x, y) for x, y in zip(best_n, best_a, strict=True)]
                    policy[(t, r, v)] = [
                        (True, arg_n[c]) if best_n[c] >= best_a[c] else (False, arg_a[c])
                        for c in range(n + 1)
                    ]
                else:
                    row = f0[:]
                    _conv_into(row, f_null, f0, cap_null)
                    _conv_into(row, f_any, f0, n)
                table[(t, r, v)] = row
    top = table[(1, 0, 0)][n]
    return top, scale, table, policy


def worst_case_bounds(
    n_atoms: int,
    horizon: int,
    alpha: int | Fraction,
    gamma_lo: Gamma,
    gamma_hi: Gamma | None = None,
) -> tuple[Fraction, Fraction]:
    """Certified `(lower, upper)` bounds on the continuum worst-case FDR.

    `lower` is the floor-cap grid value with `gamma_lo`, `upper` the ceil-cap grid value with
    `gamma_hi` (default `gamma_lo`; pass `gamma_lo <= gamma <= gamma_hi` for an irrational gamma).
    """
    hi = gamma_lo if gamma_hi is None else gamma_hi
    out = []
    for gamma, mode in ((gamma_lo, "floor"), (hi, "ceil")):
        level = plain_levels(alpha, gamma)
        top, scale, _, _ = grid_bellman(
            n_atoms, horizon, caps(level, n_atoms, horizon, mode), False
        )
        out.append(Fraction(top, scale * n_atoms))
    return out[0], out[1]


# ---------------------------------------------------------------------------------------------
# Explicit analysts for the lower bound (replayed outcome by outcome)
# ---------------------------------------------------------------------------------------------


def extract_policy(
    n_atoms: int, horizon: int, null_caps: dict[tuple[int, int], int]
) -> dict[tuple[int, ...], tuple[int, bool]]:
    """An optimal analyst of the grid problem: transcript -> (commit size, is_null).

    Transcript entries are 1 (commit) / 0 (no commit); the node of the empty transcript is
    query 1.  Only nodes with a nonempty cell and a positive commit size are listed.
    """
    _, _, _, policy = grid_bellman(n_atoms, horizon, null_caps, True)
    nodes: dict[tuple[int, ...], tuple[int, bool]] = {}

    def build(t: int, r: int, v: int, c: int, node: tuple[int, ...]) -> None:
        if t > horizon or c == 0:
            return
        is_null, k = policy[(t, r, v)][c]
        if k > 0:
            nodes[node] = (k, is_null)
            build(t + 1, r + 1, v + (1 if is_null else 0), k, node + (1,))
        build(t + 1, r, v, c - k, node + (0,))

    build(1, 0, 0, n_atoms, ())
    return nodes


def replay_policy(
    n_atoms: int,
    horizon: int,
    level: Level,
    nodes: dict[tuple[int, ...], tuple[int, bool]],
) -> dict:
    """Replay an analyst on `n_atoms` equally likely outcomes with an independent e-LOND run.

    The commit sets are consecutive blocks: the node reached by the cell `[lo, hi)` commits on
    `[lo, lo + k)`.  A null node uses `e = N / k` on its set, any other node `e = 1 / level`.
    A query commits iff `e >= 1 / level`.  Returns the exact FDR and whether every null node
    satisfies `E[e] <= 1`.
    """
    cells: dict[tuple[int, ...], tuple[int, int]] = {(): (0, n_atoms)}
    for node in sorted(nodes, key=len):
        lo, hi = cells[node]
        k, _ = nodes[node]
        cells[node + (1,)] = (lo, lo + k)
        cells[node + (0,)] = (lo + k, hi)
    total = Fraction(0)
    for s in range(n_atoms):
        node: tuple[int, ...] = ()
        r = v = 0
        for t in range(1, horizon + 1):
            if node not in nodes:
                break
            k, is_null = nodes[node]
            lo, _ = cells[node]
            lv = level(t, r)
            in_set = lo <= s < lo + k
            e = (Fraction(n_atoms, k) if is_null else 1 / lv) if in_set else Fraction(0)
            committed = lv > 0 and e >= 1 / lv
            if committed:
                r += 1
                v += 1 if is_null else 0
            node += (1 if committed else 0,)
        if r:
            total += Fraction(v, r)
    valid = all(
        Fraction(k, n_atoms) <= level(len(u) + 1, sum(u))
        for u, (k, is_null) in nodes.items()
        if is_null
    )
    return {"fdr": total / n_atoms, "nodes": len(nodes), "null_nodes_valid": valid}
