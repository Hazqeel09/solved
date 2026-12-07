"""Exact multiple-choice knapsack tools for integer bit allocation with separable distortion.

Instance: a sequence of layers; a layer is a sequence of options ``(cost, distortion)`` with
non-negative integer cost and rational distortion (int or Fraction). Exactly one option is chosen
per layer; the total cost must be at most the integer budget ``B``; the objective is the sum of
the chosen distortions. All distortion arithmetic is exact (``Fraction``).

Provided: dominance pruning, the lower convex hull with collinear points kept, the hull greedy
(Lagrangian marginal analysis), the dual lower bound and a gap certificate, the divisibility-chain
dynamic programme (exact for arbitrary distortions), the size-class dynamic programme (exact for
convex layers with uniform steps), the granularity sandwich dynamic programme, and an enumeration
oracle. See results/mixed-precision-bit-allocation/PROOF.md for statements and proofs.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

Option = tuple[int, Fraction]
Layer = list[Option]
Instance = list[Layer]


def _as_int(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name} must be an integer")
    return value


def normalize(instance: Sequence[Sequence[tuple[int, int | Fraction]]]) -> Instance:
    """Validate and convert to ``list[list[(int, Fraction)]]``. An empty instance is allowed."""
    out: Instance = []
    for layer in instance:
        if len(layer) == 0:
            raise ValueError("every layer needs at least one option")
        row: Layer = []
        for cost, dist in layer:
            cost = _as_int(cost, "cost")
            if cost < 0:
                raise ValueError("costs must be non-negative")
            if isinstance(dist, bool) or not isinstance(dist, int | Fraction):
                raise ValueError("distortion must be an int or Fraction")
            row.append((cost, Fraction(dist)))
        out.append(row)
    return out


def _check_budget(budget: int) -> int:
    return _as_int(budget, "budget")


def prune(options: Sequence[Option]) -> Layer:
    """Drop dominated options: costs strictly increasing, distortions strictly decreasing."""
    out: Layer = []
    for cost, dist in sorted(options):
        if out and out[-1][0] == cost:
            continue
        if not out or dist < out[-1][1]:
            out.append((cost, dist))
    return out


def lower_hull(options: Sequence[Option], keep_collinear: bool = True) -> Layer:
    """Lower convex hull of the pruned options. Collinear points are kept by default.

    Keeping them is needed whenever a prefix of the greedy is read at a specific budget.
    """
    hull: Layer = []
    for p in prune(options):
        while len(hull) >= 2:
            a, b = hull[-2], hull[-1]
            lhs = (a[1] - b[1]) * (p[0] - b[0])
            rhs = (b[1] - p[1]) * (b[0] - a[0])
            if (rhs > lhs) if keep_collinear else (rhs >= lhs):
                hull.pop()
            else:
                break
        hull.append(p)
    return hull


def base_cost(instance: Instance) -> int:
    """C0: the cheapest possible total cost (0 for an empty instance)."""
    return sum(min(c for c, _ in layer) for layer in instance)


def max_cost(instance: Instance) -> int:
    return sum(max(c for c, _ in layer) for layer in instance)


def brute_force(instance: Instance, budget: int, limit: int = 2_000_000) -> Fraction | None:
    """Optimum by enumeration; None if infeasible. Oracle only."""
    instance = normalize(instance)
    budget = _check_budget(budget)
    size = math.prod(len(layer) for layer in instance)
    if size > limit:
        raise ValueError("instance too large for enumeration")
    best: Fraction | None = None
    for choice in product(*instance):
        if sum(c for c, _ in choice) <= budget:
            total = sum((d for _, d in choice), Fraction(0))
            if best is None or total < best:
                best = total
    return best


@dataclass(frozen=True)
class GreedyState:
    cost: int
    distortion: Fraction
    slope: Fraction | None  # slope of the step that produced this state; None for the start


def _steps(hulls: list[Layer]) -> list[tuple[Fraction, int, int]]:
    steps = []
    for i, h in enumerate(hulls):
        for k in range(1, len(h)):
            slope = Fraction(h[k - 1][1] - h[k][1], h[k][0] - h[k - 1][0])
            steps.append((slope, i, k))
    # Slope descending; ties by (layer, position), which keeps within-layer order.
    steps.sort(key=lambda s: (-s[0], s[1], s[2]))
    return steps


def greedy_states(instance: Instance) -> list[GreedyState]:
    """All prefix states of the hull greedy, from the cheapest selection to the richest."""
    hulls = [lower_hull(layer) for layer in normalize(instance)]
    cost = sum(h[0][0] for h in hulls)
    dist = sum((h[0][1] for h in hulls), Fraction(0))
    states = [GreedyState(cost, dist, None)]
    for slope, i, k in _steps(hulls):
        cost += hulls[i][k][0] - hulls[i][k - 1][0]
        dist -= hulls[i][k - 1][1] - hulls[i][k][1]
        states.append(GreedyState(cost, dist, slope))
    return states


def _prefix_index(states: list[GreedyState], budget: int) -> int | None:
    if states[0].cost > budget:
        return None
    k = 0
    while k + 1 < len(states) and states[k + 1].cost <= budget:
        k += 1
    return k


def greedy_prefix(instance: Instance, budget: int) -> Fraction | None:
    """Distortion of the last greedy state with cost <= budget; None if infeasible."""
    budget = _check_budget(budget)
    states = greedy_states(instance)
    k = _prefix_index(states, budget)
    return None if k is None else states[k].distortion


def dual_bound(instance: Instance, budget: int) -> Fraction | None:
    """Lagrangian lower bound L(B) = D_k - (B - C_k) * lam_{k+1}; None if infeasible.

    Valid for arbitrary distortions (non-convex included). Equals the LP relaxation value.
    """
    budget = _check_budget(budget)
    states = greedy_states(instance)
    k = _prefix_index(states, budget)
    if k is None:
        return None
    if k + 1 == len(states):
        return states[k].distortion
    nxt_slope = states[k + 1].slope
    assert nxt_slope is not None
    return states[k].distortion - (budget - states[k].cost) * nxt_slope


def greedy_skip(instance: Instance, budget: int) -> Fraction | None:
    """Feasible value: hull greedy that, when a step does not fit, closes that layer and goes on."""
    budget = _check_budget(budget)
    hulls = [lower_hull(layer) for layer in normalize(instance)]
    cost = sum(h[0][0] for h in hulls)
    if cost > budget:
        return None
    pos = [0] * len(hulls)
    blocked: set[int] = set()
    for _, i, k in _steps(hulls):
        if i in blocked or pos[i] != k - 1:
            continue
        extra = hulls[i][k][0] - hulls[i][k - 1][0]
        if cost + extra <= budget:
            cost += extra
            pos[i] = k
        else:
            blocked.add(i)
    return sum((hulls[i][pos[i]][1] for i in range(len(hulls))), Fraction(0))


def exact_gcd_budget(instance: Instance, budget: int) -> int | None:
    """Replace B by C0 + g*floor((B-C0)/g), g = gcd of cost increments (same optimum)."""
    instance = normalize(instance)
    budget = _check_budget(budget)
    c0 = base_cost(instance)
    if budget < c0:
        return None
    g = 0
    for layer in instance:
        lo = min(c for c, _ in layer)
        for c, _ in layer:
            g = math.gcd(g, c - lo)
    return budget if g == 0 else c0 + g * ((budget - c0) // g)


def _granularity(instance: Instance) -> int:
    g = 0
    for layer in instance:
        for c, _ in layer:
            g = math.gcd(g, c)
    return max(g, 1)


def sandwich_dp(
    instance: Instance, budget: int, granularity: int
) -> tuple[Fraction | None, Fraction | None]:
    """Granularity sandwich ``(lower, upper)`` with ``lower <= OPT <= upper``.

    lower: costs floor(c/G), budget floor(B/G) (relaxation); upper: costs ceil(c/G) (restriction,
    feasible for the original). ``lower`` is None only when the relaxation is infeasible (then the
    original is infeasible too); the converse can fail. ``upper`` is None when the restriction is infeasible; this does
    not prove the original infeasible. When G divides every cost, lower == upper == OPT.
    """
    instance = normalize(instance)
    budget = _check_budget(budget)
    g = _as_int(granularity, "granularity")
    if g < 1:
        raise ValueError("granularity must be positive")
    if budget < 0:
        return None, None
    cap = budget // g

    def run(round_cost) -> Fraction | None:
        table: dict[int, Fraction] = {0: Fraction(0)}
        for layer in instance:
            nxt: dict[int, Fraction] = {}
            for s, v in table.items():
                for c, d in layer:
                    s2 = s + round_cost(c)
                    if s2 <= cap and (s2 not in nxt or v + d < nxt[s2]):
                        nxt[s2] = v + d
            if not nxt:
                return None
            table = nxt
        return min(table.values())

    return run(lambda c: c // g), run(lambda c: -(-c // g))


def coarse_granularity(instance: Instance, budget: int, max_units: int) -> int:
    """Smallest multiple of the cost gcd with floor(B/G) <= max_units (G=gcd if it already is)."""
    g = _granularity(normalize(instance))
    if max_units < 1:
        raise ValueError("max_units must be positive")
    while budget // g > max_units:
        g *= 2
    return g


def chain_units(instance: Instance) -> list[int] | None:
    """Sorted gcd units of the layers with at least two options, if they form a divisibility chain."""
    instance = normalize(instance)
    units = []
    for layer in instance:
        lo = min(c for c, _ in layer)
        g = 0
        for c, _ in layer:
            g = math.gcd(g, c - lo)
        if g > 0:
            units.append(g)
    units.sort()
    if any(b % a for a, b in zip(units, units[1:], strict=False)):
        return None
    return units


def chain_dp(instance: Instance, budget: int) -> Fraction | None:
    """Exact optimum when the layer units form a divisibility chain; arbitrary distortions.

    Raises ValueError if the units (gcd of each layer's cost increments) are not a chain.
    Returns None if infeasible.
    """
    instance = normalize(instance)
    budget = _check_budget(budget)
    if chain_units(instance) is None:
        raise ValueError("layer units do not form a divisibility chain")
    c0 = base_cost(instance)
    if budget < c0:
        return None
    constant = Fraction(0)
    active: list[tuple[int, int, Layer]] = []  # (unit, min cost, layer)
    for layer in instance:
        lo = min(c for c, _ in layer)
        g = 0
        for c, _ in layer:
            g = math.gcd(g, c - lo)
        if g == 0:
            constant += min(d for _, d in layer)
        else:
            active.append((g, lo, layer))
    if not active:
        return constant
    active.sort(key=lambda t: t[0])
    rest = budget - c0
    # future[i]: largest total increment still spendable by layers i, i+1, ...
    future = [0] * (len(active) + 1)
    for i in range(len(active) - 1, -1, -1):
        u, lo, layer = active[i]
        future[i] = future[i + 1] + max(c - lo for c, _ in layer)
    table: dict[int, Fraction] = {min(rest // active[0][0], future[0] // active[0][0]): Fraction(0)}
    for i, (u, lo, layer) in enumerate(active):
        last = i + 1 == len(active)
        ratio = 1 if last else active[i + 1][0] // u
        cap = 0 if last else future[i + 1] // active[i + 1][0]
        nxt: dict[int, Fraction] = {}
        for p, v in table.items():
            for c, d in layer:
                t = (c - lo) // u
                if t <= p:
                    p2 = (p - t) // ratio
                    if not last:
                        p2 = min(p2, cap)
                    w = v + d
                    if p2 not in nxt or w < nxt[p2]:
                        nxt[p2] = w
        table = nxt
    return constant + min(table.values())


def _class_structure(instance: Instance) -> dict[int, list[list[Fraction]]]:
    """Group layers by step unit; each layer must be contiguous, uniform-step and convex."""
    classes: dict[int, list[list[Fraction]]] = {}
    for layer in instance:
        pts = sorted(layer)
        if len(pts) == 1:
            continue
        unit = pts[1][0] - pts[0][0]
        if unit <= 0 or any(b[0] - a[0] != unit for a, b in zip(pts, pts[1:], strict=False)):
            raise ValueError("class_dp needs uniform contiguous cost steps in every layer")
        drops = [a[1] - b[1] for a, b in zip(pts, pts[1:], strict=False)]
        if any(x <= 0 for x in drops) or any(x < y for x, y in zip(drops, drops[1:], strict=False)):
            raise ValueError("class_dp needs strictly decreasing, convex distortions")
        classes.setdefault(unit, []).append(drops)
    return classes


def class_dp(instance: Instance, budget: int) -> Fraction | None:
    """Exact optimum for layers with uniform contiguous steps and convex distortions.

    Layers are grouped by step unit. Cost is exponential only in the number of classes.
    Returns None if infeasible; raises ValueError if the structure does not hold.
    """
    instance = normalize(instance)
    budget = _check_budget(budget)
    c0 = base_cost(instance)
    classes = _class_structure(instance)
    if budget < c0:
        return None
    top = sum((min(layer)[1] for layer in instance), Fraction(0))  # distortion at cheapest option
    units = sorted(classes)
    gains: list[list[Fraction]] = []  # cumulative best gain for t increments of each class
    for u in units:
        drops = sorted((x for ds in classes[u] for x in ds), reverse=True)
        cum = [Fraction(0)]
        for x in drops:
            cum.append(cum[-1] + x)
        gains.append(cum)
    best = Fraction(0)

    def search(idx: int, rest: int, acc: Fraction) -> None:
        nonlocal best
        u, cum = units[idx], gains[idx]
        cap = len(cum) - 1
        if idx == len(units) - 1:
            best = max(best, acc + cum[min(cap, rest // u)])
            return
        for t in range(min(cap, rest // u) + 1):
            search(idx + 1, rest - t * u, acc + cum[t])

    if units:
        search(0, budget - c0, Fraction(0))
    return top - best


@dataclass(frozen=True)
class Certificate:
    """lower <= OPT <= upper. exact is True only when lower == upper."""

    lower: Fraction
    upper: Fraction
    gap: Fraction
    exact: bool
    method: str


def certify(instance: Instance, budget: int) -> Certificate | None:
    """Certified bounds on OPT(B) from the dual bound and the greedy; None if infeasible.

    Uses the gcd-reduced budget, since every selection costs C0 plus a multiple of the gcd.
    """
    instance = normalize(instance)
    budget = _check_budget(budget)
    reduced = exact_gcd_budget(instance, budget)
    if reduced is None:
        return None
    lower = dual_bound(instance, reduced)
    upper = greedy_skip(instance, reduced)
    prefix = greedy_prefix(instance, reduced)
    assert lower is not None and upper is not None and prefix is not None
    upper = min(upper, prefix)
    gap = upper - lower
    return Certificate(lower, upper, gap, gap == 0, "dual-bound/greedy")


# ---------------------------------------------------------------------------------------------
# Lagrangian core solver (exact), certified frontier, separable majorant, cross-term moments.
# The core method (dual bound, reduced-cost fixing, DP over a core) is classical: Dyer, Kayal and
# Walker 1984; Pisinger 1995. See PROOF.md, T8-T11.


@dataclass(frozen=True)
class CoreSolution:
    """``lower <= OPT <= upper``; ``selection[i]`` indexes layer ``i`` of the normalized instance.

    ``status``: ``optimal`` (upper == OPT), ``within_eps`` (upper <= OPT + eps), ``gap_only`` (state
    cap hit; only the incumbent and ``lower`` are claimed) or ``infeasible``.
    """

    status: str
    upper: Fraction | None
    lower: Fraction | None
    selection: tuple[int, ...]


def _lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def _int_layers(instance: Instance) -> tuple[list[list[tuple[int, int]]], int]:
    den = 1
    for layer in instance:
        for _, d in layer:
            den = _lcm(den, d.denominator)
    return [[(c, int(d * den)) for c, d in layer] for layer in instance], den


def _prune_idx(layer: Sequence[tuple[int, int]]) -> list[tuple[int, int, int]]:
    out: list[tuple[int, int, int]] = []
    for c, d, j in sorted((c, d, j) for j, (c, d) in enumerate(layer)):
        if out and out[-1][0] == c:
            continue
        if not out or d < out[-1][1]:
            out.append((c, d, j))
    return out


def _hull_idx(pts: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    h: list[tuple[int, int, int]] = []
    for p in pts:
        while len(h) >= 2:
            a, b = h[-2], h[-1]
            if (a[1] - b[1]) * (p[0] - b[0]) < (b[1] - p[1]) * (b[0] - a[0]):
                h.pop()
            else:
                break
        h.append(p)
    return h


def core_solve(
    instance: Instance, budget: int, *, eps: Fraction | int = 0, max_states: int = 200_000
) -> CoreSolution:
    """Exact solver: dual bound, reduced-cost fixing, bounded Pareto DP (distortions arbitrary)."""
    instance = normalize(instance)
    budget = _check_budget(budget)
    eps = Fraction(eps)
    if eps < 0:
        raise ValueError("eps must be non-negative")
    layers, den = _int_layers(instance)
    n = len(layers)
    pl = [_prune_idx(layer) for layer in layers]
    c0 = sum(layer[0][0] for layer in pl)
    if c0 > budget:
        return CoreSolution("infeasible", None, None, ())
    hulls = [_hull_idx(layer) for layer in pl]
    segs = sorted(
        (
            (Fraction(h[k][1] - h[k + 1][1], h[k + 1][0] - h[k][0]), i, k + 1)
            for i, h in enumerate(hulls)
            for k in range(len(h) - 1)
        ),
        key=lambda s: (-s[0], s[1], s[2]),
    )
    cost, dg, pos = c0, sum(h[0][1] for h in hulls), [0] * n
    brk: Fraction | None = None
    for lam, i, k in segs:
        dc = hulls[i][k][0] - hulls[i][k - 1][0]
        if cost + dc > budget:
            brk = lam
            break
        cost += dc
        dg -= hulls[i][k - 1][1] - hulls[i][k][1]
        pos[i] = k
    if brk is None or cost == budget:
        sel0 = tuple(hulls[i][pos[i]][2] for i in range(n))
        return CoreSolution("optimal", Fraction(dg, den), Fraction(dg, den), sel0)
    p_, q_ = brk.numerator, brk.denominator
    lbq = q_ * dg - p_ * (budget - cost)
    idx, cc, blocked = [0] * n, c0, set()
    for _, i, k in segs:
        if i in blocked or idx[i] != k - 1:
            continue
        dc = hulls[i][k][0] - hulls[i][k - 1][0]
        if cc + dc <= budget:
            cc += dc
            idx[i] = k
        else:
            blocked.add(i)
    cur = [hulls[i][idx[i]] for i in range(n)]
    cost = sum(p[0] for p in cur)
    improved = True
    while improved:
        improved = False
        for i in range(n):
            room = budget - (cost - cur[i][0])
            best = cur[i]
            for p in pl[i]:
                if p[0] <= room and p[1] < best[1]:
                    best = p
            if best is not cur[i]:
                cost += best[0] - cur[i][0]
                cur[i] = best
                improved = True
    ub = sum(p[1] for p in cur)
    sel = [p[2] for p in cur]

    def done(status: str) -> CoreSolution:
        return CoreSolution(status, Fraction(ub, den), Fraction(lbq, q_ * den), tuple(sel))

    eps_q = q_ * eps * den
    e = Fraction(q_ * ub - lbq) / 2
    seq: list[Fraction] = []
    while e > eps_q and len(seq) < 6:
        seq.append(e)
        e /= 8
    eps_list = [*seq, eps_q]
    for e_q in eps_list:
        thr = q_ * ub - lbq - e_q
        if thr <= 0:
            continue
        core: list[tuple[int, list[tuple[int, int, int]]]] = []
        cf = 0
        for i, layer in enumerate(pl):
            mv = min(q_ * p[1] + p_ * p[0] for p in layer)
            keep = [(p[0], p[2], q_ * p[1] + p_ * p[0] - mv) for p in layer]
            keep = [p for p in keep if p[2] < thr]
            if len(keep) == 1:
                cf += keep[0][0]
            else:
                core.append((i, keep))
        if cf > budget:
            continue
        m = len(core)
        minrem = [0] * (m + 1)
        maxrem = [0] * (m + 1)
        for k in range(m - 1, -1, -1):
            cs = [p[0] for p in core[k][1]]
            minrem[k] = minrem[k + 1] + min(cs)
            maxrem[k] = maxrem[k + 1] + max(cs)
        states: dict[int, tuple[int, int]] = {cf: (-p_ * cf, 0)}
        backs: list[dict[int, tuple[int, int]]] = []
        for k in range(m):
            new: dict[int, tuple[int, int]] = {}
            bk: dict[int, tuple[int, int]] = {}
            for cs_, (_, r) in states.items():
                for oi, (c, _orig, rr) in enumerate(core[k][1]):
                    c2 = cs_ + c
                    if c2 + minrem[k + 1] > budget:
                        continue
                    r2 = r + rr
                    slack = budget - c2 - maxrem[k + 1]
                    if r2 + (p_ * slack if slack > 0 else 0) >= thr:
                        continue
                    v2 = r2 - p_ * c2
                    if c2 not in new or v2 < new[c2][0]:
                        new[c2] = (v2, r2)
                        bk[c2] = (cs_, oi)
            kept: dict[int, tuple[int, int]] = {}
            bestv: int | None = None
            for c2, (v2, r2) in sorted(new.items()):
                if bestv is None or v2 < bestv:
                    kept[c2] = (v2, r2)
                    bestv = v2
            if len(kept) > max_states:
                return done("gap_only")
            states = kept
            backs.append(bk)
            if not states:
                break
        if states:
            cb = min(states, key=lambda c_: (states[c_][0], c_))
            if lbq + states[cb][1] + p_ * (budget - cb) < q_ * ub:
                chosen: dict[int, int] = {}
                ccur = cb
                for k in range(m - 1, -1, -1):
                    cprev, oi = backs[k][ccur]
                    chosen[core[k][0]] = core[k][1][oi][1]
                    ccur = cprev
                new_sel = []
                for i, layer in enumerate(pl):
                    if i in chosen:
                        new_sel.append(chosen[i])
                    else:
                        mv = min(q_ * p[1] + p_ * p[0] for p in layer)
                        new_sel.append(
                            next(p[2] for p in layer if q_ * p[1] + p_ * p[0] - mv < thr)
                        )
                sel = new_sel
                ub = sum(layers[i][sel[i]][1] for i in range(n))
    return done("optimal" if eps == 0 or q_ * ub - lbq <= 0 else "within_eps")


@dataclass(frozen=True)
class FrontierPoint:
    cost: int
    distortion: Fraction
    selection: tuple[int, ...]
    exact: bool


def frontier_certificate(
    instance: Instance, eps: Fraction | int = 0, *, max_solves: int = 10_000
) -> tuple[list[FrontierPoint], Fraction]:
    """Frontier points and ``certified_eps``: for every ``B >= C0`` the best listed point with cost
    ``<= B`` has distortion ``<= OPT(B) + certified_eps`` (T9)."""
    instance = normalize(instance)
    eps = Fraction(eps)
    if eps < 0:
        raise ValueError("eps must be non-negative")
    states = _hull_selection_states(instance)
    nodes: dict[int, Fraction] = {c: d for c, d, _ in states}
    listed: dict[int, FrontierPoint] = {c: FrontierPoint(c, d, s, True) for c, d, s in states}
    todo = list(itertools.pairwise(sorted(nodes)))
    solves = 0
    while todo:
        a, b = todo.pop()
        if nodes[a] - nodes[b] <= eps or b - a <= 1 or solves >= max_solves:
            continue
        bm = (a + b) // 2
        solves += 1
        sol = core_solve(instance, bm)
        assert sol.upper is not None
        c = sum(instance[i][sol.selection[i]][0] for i in range(len(instance)))
        if sol.status != "optimal":
            listed.setdefault(c, FrontierPoint(c, sol.upper, sol.selection, False))
            continue
        nodes[bm] = sol.upper
        listed[c] = FrontierPoint(c, sol.upper, sol.selection, True)
        if sol.upper == nodes[a]:
            todo.append((bm, b))
        else:
            todo.append((a, bm))
            todo.append((bm, b))
    out: list[FrontierPoint] = []
    for cost in sorted(listed):
        if not out or listed[cost].distortion < out[-1].distortion:
            out.append(listed[cost])
    ks = sorted(nodes)
    achieved = max((nodes[a] - nodes[b] for a, b in itertools.pairwise(ks) if b - a > 1), default=0)
    return out, Fraction(max(achieved, 0))


def _hull_selection_states(instance: Instance) -> list[tuple[int, Fraction, tuple[int, ...]]]:
    """Greedy states with selections as indices into the normalized instance layers."""
    index = [{opt: j for j, opt in enumerate(layer)} for layer in instance]
    hulls = [lower_hull(layer) for layer in instance]
    pos = [0] * len(hulls)
    cost = sum(h[0][0] for h in hulls)
    dist = sum((h[0][1] for h in hulls), Fraction(0))

    def sel() -> tuple[int, ...]:
        return tuple(index[i][hulls[i][pos[i]]] for i in range(len(hulls)))

    out = [(cost, dist, sel())]
    for _, i, k in _steps(hulls):
        cost += hulls[i][k][0] - hulls[i][k - 1][0]
        dist -= hulls[i][k - 1][1] - hulls[i][k][1]
        pos[i] = k
        out.append((cost, dist, sel()))
    return out


def separable_majorant(
    costs: Sequence[Sequence[int]],
    first_order: Sequence[Sequence[Fraction]],
    squared_norms: Sequence[Sequence[Fraction]],
    gamma: Sequence[Fraction],
) -> tuple[Instance, Instance]:
    """Upper and lower separable envelopes ``g_ij +- gamma_i u_ij^2 / 2`` as MCKP instances.

    Under A1 (loss is C^2 on an open set containing the convex hull K of theta0 together with the
    quantized weight sets; theta0 itself must lie in K) and A2 (``gamma_i`` is
    ``sum_j Gamma_ij p_j / p_i`` for a symmetric non-negative matrix ``Gamma`` bounding the
    operator norms of the Hessian blocks there, any ``p > 0``), ``lower(x) <= loss(theta0 + Delta(x))
    - loss(theta0) <= upper(x)`` for every selection ``x`` (T10).
    """
    if not (len(costs) == len(first_order) == len(squared_norms) == len(gamma)):
        raise ValueError("per-layer inputs must have equal length")
    upper: Instance = []
    lower: Instance = []
    for c_row, g_row, u_row, gam in zip(costs, first_order, squared_norms, gamma, strict=True):
        if not (len(c_row) == len(g_row) == len(u_row)) or Fraction(gam) < 0:
            raise ValueError("inconsistent or negative majorant inputs")
        if any(Fraction(u) < 0 for u in u_row):
            raise ValueError("squared norms must be non-negative")
        upper.append(
            [
                (c, Fraction(g) + Fraction(gam) * Fraction(u) / 2)
                for c, g, u in zip(c_row, g_row, u_row, strict=True)
            ]
        )
        lower.append(
            [
                (c, Fraction(g) - Fraction(gam) * Fraction(u) / 2)
                for c, g, u in zip(c_row, g_row, u_row, strict=True)
            ]
        )
    return upper, lower


def majorant_regret_bound(
    upper: Instance, lower: Instance, budget: int
) -> tuple[CoreSolution, Fraction] | None:
    """Minimise the upper envelope; return it with ``U(x) - LB(min lower)``, an upper bound on
    ``loss(x) - loss(x_opt)`` under A1/A2 (T10). ``None`` if infeasible."""
    up = core_solve(upper, budget)
    if up.status == "infeasible":
        return None
    lo = core_solve(lower, budget)
    assert up.upper is not None and lo.lower is not None
    return up, up.upper - lo.lower


def cross_term_moments(
    blocks: Sequence[Sequence[Sequence[Sequence[Fraction]]]], scales: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Exact ``(E[cross], Var[cross])`` for independent zero-mean perturbations with
    ``E[D_i D_i^T] = s_i^2 I`` and the second-order cross term ``sum_{i<j} D_i^T H_ij D_j`` (T11).

    ``blocks[i][j]`` is the matrix ``H_ij`` (``H_ji = H_ij^T``). Returns ``(0, sum_{i<j}
    s_i^2 s_j^2 ||H_ij||_F^2)``.
    """
    m = len(scales)
    var = Fraction(0)
    for i in range(m):
        for j in range(i + 1, m):
            frob = sum((Fraction(x) ** 2 for row in blocks[i][j] for x in row), Fraction(0))
            var += Fraction(scales[i]) ** 2 * Fraction(scales[j]) ** 2 * frob
    return Fraction(0), var
