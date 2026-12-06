"""Exact black pebbling numbers and visit-rule boundary complexity for small DAGs.

Definitions follow Bilardi and De Stefani, "The DAG Visit Approach for Pebbling and I/O Lower
Bounds" (FSTTCS 2022, Definitions 1-4). A DAG on vertices ``0..n-1`` is given as a list of
edges ``(u, v)`` meaning that ``u`` is an immediate predecessor of ``v``. All arithmetic is on
Python integers; vertex sets are bitmasks.

* ``pebbling_number`` is the least ``k`` such that some sequence of moves, never holding more
  than ``k`` pebbles, places a pebble on every vertex at least once. Moves: place a pebble on
  a vertex whose predecessors all carry pebbles; remove a pebble. With ``sliding=True`` one
  may also move a pebble from a predecessor onto the vertex. Recomputation is allowed.
* ``max_boundary_complexity`` is ``max_r b_r(G^R)`` over every visit rule ``r`` of the
  reverse DAG ``G^R`` (Definition 1), including enabler families that contain the empty set.
  Rules are enumerated up to their exact behaviour (which sets enable a vertex and which sets
  put it on the boundary), so the enumeration covers all of Definition 1 without repeats.

Both computations are exponential; they are exact oracles for roughly ``n <= 7``.
"""

from collections import deque
from itertools import product

MAX_VERTICES = 10


def _popcount(x):
    return bin(x).count("1")


def validate_dag(n, edges):
    """Return the edge list as tuples after checking that it is a DAG on ``0..n-1``.

    Raises ``ValueError`` for ``n < 1`` or ``n > 10``, non-integer or out-of-range
    endpoints, loops, repeated edges and directed cycles.
    """
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= MAX_VERTICES:
        raise ValueError(f"n must be an integer in 1..{MAX_VERTICES}")
    out = []
    for edge in edges:
        if len(edge) != 2:
            raise ValueError("edges are pairs (u, v)")
        u, v = edge
        for x in (u, v):
            if not isinstance(x, int) or isinstance(x, bool) or not 0 <= x < n:
                raise ValueError(f"vertex out of range: {x!r}")
        if u == v:
            raise ValueError("loops are not allowed")
        out.append((u, v))
    if len(set(out)) != len(out):
        raise ValueError("repeated edge")
    indeg = [0] * n
    for _, v in out:
        indeg[v] += 1
    queue = [v for v in range(n) if indeg[v] == 0]
    seen = 0
    while queue:
        u = queue.pop()
        seen += 1
        for a, b in out:
            if a == u:
                indeg[b] -= 1
                if indeg[b] == 0:
                    queue.append(b)
    if seen != n:
        raise ValueError("the graph has a directed cycle")
    return out


def pebbling_schedule(n, edges, sliding=False, limit=None):
    """Return ``(k, moves)`` for the least ``k`` and one optimal schedule.

    ``moves`` is a list of ``("place", v)``, ``("remove", v)`` or ``("slide", u, v)``. If
    ``limit`` is given, only ``k <= limit`` is searched and ``(None, None)`` is returned when
    that is not enough. The search is a breadth-first search over (pebbled set, ever-pebbled
    set), so a returned ``k`` is a proved minimum.
    """
    edges = validate_dag(n, edges)
    pre = [0] * n
    for u, v in edges:
        pre[v] |= 1 << u
    full = (1 << n) - 1
    top = n if limit is None else min(limit, n)
    for k in range(1, top + 1):
        start = (0, 0)
        parent = {start: None}
        queue = deque([start])
        while queue:
            state = queue.popleft()
            pebbled, done = state
            if done == full:
                moves = []
                while parent[state] is not None:
                    state, move = parent[state]
                    moves.append(move)
                return k, moves[::-1]
            for v in range(n):
                bit = 1 << v
                options = []
                if pebbled & bit:
                    options.append(((pebbled & ~bit, done), ("remove", v)))
                elif pre[v] & pebbled == pre[v]:
                    if _popcount(pebbled) + 1 <= k:
                        options.append(((pebbled | bit, done | bit), ("place", v)))
                    if sliding:
                        for u in range(n):
                            if pre[v] >> u & 1:
                                nxt = ((pebbled & ~(1 << u)) | bit, done | bit)
                                options.append((nxt, ("slide", u, v)))
                for nxt, move in options:
                    if nxt not in parent:
                        parent[nxt] = (state, move)
                        queue.append(nxt)
    return None, None


def pebbling_number(n, edges, sliding=False):
    """Least number of pebbles that pebbles every vertex at least once (see module doc)."""
    return pebbling_schedule(n, edges, sliding)[0]


def replay_schedule(n, edges, moves, sliding=False):
    """Check a schedule move by move; return ``(peak pebbles, every vertex pebbled)``.

    Raises ``ValueError`` on an illegal move. Independent of the search in
    ``pebbling_schedule``.
    """
    edges = validate_dag(n, edges)
    preds = [{u for u, v in edges if v == w} for w in range(n)]
    held, ever, peak = set(), set(), 0
    for move in moves:
        if move[0] == "remove":
            if move[1] not in held:
                raise ValueError("removing an absent pebble")
            held.discard(move[1])
        elif move[0] == "place":
            if move[1] in held or not preds[move[1]] <= held:
                raise ValueError("illegal placement")
            held.add(move[1])
            ever.add(move[1])
        elif move[0] == "slide" and sliding:
            _, u, v = move
            if u not in preds[v] or v in held or not preds[v] <= held:
                raise ValueError("illegal slide")
            held.discard(u)
            held.add(v)
            ever.add(v)
        else:
            raise ValueError(f"unknown move {move!r}")
        peak = max(peak, len(held))
    return peak, len(ever) == n


_SIGNATURES = {}


def family_signatures(k, allow_empty=True):
    """Distinct behaviours of non-empty families of subsets of a ``k``-set (``k <= 3``).

    A behaviour is a pair ``(enable, boundary)`` of tuples indexed by the subset ``T`` of the
    ``k`` predecessors, as a bitmask: ``enable[T]`` says some enabler is contained in ``T``
    (including the empty enabler) and ``boundary[T]`` says some non-empty enabler is. With
    ``allow_empty=False`` families containing the empty set are dropped when ``k > 0``
    (a vertex with no predecessors keeps the empty enabler, its only option). The numbers of
    behaviours for ``k = 0, 1, 2, 3`` are 1, 3, 9, 37 (with the empty enabler allowed).
    """
    if not isinstance(k, int) or not 0 <= k <= 3:
        raise ValueError("k must be an integer in 0..3")
    key = (k, allow_empty)
    if key not in _SIGNATURES:
        subsets = range(1 << k)
        found = set()
        for family in range(1, 1 << (1 << k)):
            members = [q for q in subsets if family >> q & 1]
            if not allow_empty and k > 0 and 0 in members:
                continue
            enable = tuple(any(q & t == q for q in members) for t in subsets)
            boundary = tuple(any(q and q & t == q for q in members) for t in subsets)
            found.add((enable, boundary))
        _SIGNATURES[key] = sorted(found)
    return _SIGNATURES[key]


def _rule_options(n, edges, allow_empty):
    """For each vertex, its rule behaviours as (enable mask over S, boundary mask over S)."""
    reverse_pre = [[] for _ in range(n)]
    for u, v in edges:
        reverse_pre[u].append(v)
    options = []
    for v in range(n):
        preds = reverse_pre[v]
        if len(preds) > 3:
            raise ValueError("in-degree above 3 in the reverse DAG is not supported")
        row = []
        for enable, boundary in family_signatures(len(preds), allow_empty):
            en_mask = bd_mask = 0
            for s in range(1 << n):
                if s >> v & 1:
                    continue
                t = sum(1 << i for i, u in enumerate(preds) if s >> u & 1)
                if enable[t]:
                    en_mask |= 1 << s
                if boundary[t]:
                    bd_mask |= 1 << s
            row.append((en_mask, bd_mask))
        options.append(row)
    return options


_ORDER = {}


def _sets_by_size(n):
    if n not in _ORDER:
        _ORDER[n] = sorted(range(1 << n), key=_popcount)
    return _ORDER[n]


def _boundary_complexity(n, rule):
    """``b_r`` for one rule given as per-vertex (enable, boundary) masks (Definition 4)."""
    unreachable = n + 1
    best = [unreachable] * (1 << n)
    best[0] = 0
    for s in _sets_by_size(n)[1:]:
        low = unreachable
        for v in range(n):
            if s >> v & 1:
                prev = s ^ (1 << v)
                if rule[v][0] >> prev & 1 and best[prev] < low:
                    low = best[prev]
        if low < unreachable:
            size = sum(rule[v][1] >> s & 1 for v in range(n))
            best[s] = max(low, size)
    return best[(1 << n) - 1]


def max_boundary_complexity(n, edges, allow_empty=True, part=None):
    """Return ``(max_r b_r(G^R), number of rule behaviours examined)``.

    ``allow_empty=False`` restricts to rules whose enabler families avoid the empty set at
    vertices with predecessors in ``G^R``; this never changes the maximum, because adding the
    empty enabler leaves every boundary unchanged and only enlarges the set of visits. Rules
    are enumerated as the product of per-vertex behaviours; ``part=(i, m)`` examines every
    ``m``-th rule starting at ``i`` (for splitting across processes; maxima combine by max).
    """
    edges = validate_dag(n, edges)
    options = _rule_options(n, edges, allow_empty)
    best, count = -1, 0
    for index, combo in enumerate(product(*[range(len(o)) for o in options])):
        if part is not None and index % part[1] != part[0]:
            continue
        count += 1
        value = _boundary_complexity(n, [options[v][c] for v, c in enumerate(combo)])
        best = max(best, value)
    return best, count


def top_boundary_complexity(n, edges):
    """``b_r(G^R)`` for the rule that enables ``v`` only when all its ``G^R``-predecessors
    have been visited (a single enabler: all of them). Raw rule, not a maximum."""
    edges = validate_dag(n, edges)
    pre = [0] * n
    for u, v in edges:
        pre[u] |= 1 << v
    unreachable = n + 1
    best = [unreachable] * (1 << n)
    best[0] = 0
    for s in _sets_by_size(n)[1:]:
        size = sum(1 for v in range(n) if not s >> v & 1 and pre[v] and pre[v] & s == pre[v])
        low = min(
            (
                best[s & ~(1 << v)]
                for v in range(n)
                if s >> v & 1 and pre[v] & s & ~(1 << v) == pre[v]
            ),
            default=unreachable,
        )
        best[s] = unreachable if low >= unreachable else max(low, size)
    return best[(1 << n) - 1]


def is_visit_tight(n, edges):
    """True iff ``pebbling_number(G) == max_r b_r(G^R) + 1`` (no sliding)."""
    return pebbling_number(n, edges) == max_boundary_complexity(n, edges, allow_empty=False)[0] + 1
