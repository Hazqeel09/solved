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

import heapq
from collections import deque
from itertools import product

MAX_VERTICES = 10


def _popcount(x):
    return bin(x).count("1")


def validate_dag(n, edges, max_vertices=MAX_VERTICES):
    """Return the edge list as tuples after checking that it is a DAG on ``0..n-1``.

    Raises ``ValueError`` for ``n < 1`` or ``n > max_vertices`` (10 unless a caller with a
    cheaper search asks for more), non-integer or out-of-range endpoints, loops, repeated
    edges and directed cycles.
    """
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= max_vertices:
        raise ValueError(f"n must be an integer in 1..{max_vertices}")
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


def replay_schedule(n, edges, moves, sliding=False, max_vertices=MAX_VERTICES):
    """Check a schedule move by move; return ``(peak pebbles, every vertex pebbled)``.

    Raises ``ValueError`` on an illegal move. Independent of the search in
    ``pebbling_schedule``.
    """
    edges = validate_dag(n, edges, max_vertices)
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


# --------------------------------------------------------------------------------------------
# Single-sink DAGs: pebbling the sink, one-shot optimum, and the model families of the
# ``transformer-dag-pebbling`` entry (series sandwich, residual chains, stacked transformer
# blocks, series-parallel DAGs).
# --------------------------------------------------------------------------------------------

MAX_SINK_VERTICES = 64


def single_sink(n, edges, max_vertices=MAX_SINK_VERTICES):
    """Return the unique sink after checking that every vertex is an ancestor of it.

    On such DAGs "the sink carries a pebble at some time" is equivalent to "every vertex has
    carried a pebble" (placing a vertex needs all its predecessors pebbled at that moment), so
    the entry-wide pebbling number of ``pebbling_number`` equals ``sink_pebbling_number``.
    Raises ``ValueError`` otherwise.
    """
    edges = validate_dag(n, edges, max_vertices)
    has_out = {u for u, _ in edges}
    sinks = [v for v in range(n) if v not in has_out]
    if len(sinks) != 1:
        raise ValueError("the DAG must have exactly one sink")
    preds = [[] for _ in range(n)]
    for u, v in edges:
        preds[v].append(u)
    seen = {sinks[0]}
    stack = [sinks[0]]
    while stack:
        for u in preds[stack.pop()]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    if len(seen) != n:
        raise ValueError("every vertex must be an ancestor of the sink")
    return sinks[0]


def sink_pebbling_number(n, edges, sliding=False, pinned=None, max_vertices=MAX_SINK_VERTICES):
    """Least peak number of pebbles that puts a pebble on the sink (recomputation allowed).

    Same game as ``pebbling_number`` (sources can always be pebbled, a pebble may be removed at
    any time, ``sliding`` adds the move of sliding a predecessor's pebble onto the vertex), but
    the search is a depth-first search over the sets of at most ``k`` pebbles, which is
    exponentially smaller than the search over (pebbled, ever-pebbled) pairs; it is exact on
    single-sink DAGs in which every vertex is an ancestor of the sink (see ``single_sink``).

    With ``pinned=m`` (a source) the run starts with a pebble on ``m`` and never removes or
    slides it: this is ``p_pin`` of the series sandwich. A pinned pebble counts towards ``k``.
    """
    sink = single_sink(n, edges, max_vertices)
    pre = [0] * n
    preds = [[] for _ in range(n)]
    for u, v in edges:
        pre[v] |= 1 << u
        preds[v].append(u)
    start = 0
    keep = 0
    if pinned is not None:
        if not isinstance(pinned, int) or isinstance(pinned, bool) or not 0 <= pinned < n:
            raise ValueError("pinned must be a vertex")
        if pre[pinned]:
            raise ValueError("a pinned vertex must be a source")
        start = keep = 1 << pinned
    target = 1 << sink
    for k in range(max(1, _popcount(start)), n + 1):
        seen = {start}
        stack = [start]
        while stack:
            cfg = stack.pop()
            if cfg & target:
                return k
            size = _popcount(cfg)
            moves = []
            removable = cfg & ~keep
            while removable:
                low = removable & -removable
                removable ^= low
                moves.append(cfg ^ low)
            for v in range(n):
                bit = 1 << v
                if cfg & bit or pre[v] & cfg != pre[v]:
                    continue
                if size < k:
                    moves.append(cfg | bit)
                if sliding:
                    for u in preds[v]:
                        if not keep >> u & 1:
                            moves.append((cfg | bit) & ~(1 << u))
            for nxt in moves:
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
    raise AssertionError("unreachable: n pebbles always suffice")


def one_shot_peak(
    n, edges, sliding=False, weights=None, pinned=None, max_vertices=MAX_SINK_VERTICES
):
    """Least peak weight over topological orders that compute every vertex exactly once.

    Model (the one-shot register model, also what ``arah.arch.taped`` computes): a vertex stays
    live from its computation until all its successors are computed; the sink stays live to the
    end. Computing ``v`` at total live weight ``L`` costs a peak of ``L + w(v)``; with
    ``sliding`` the weight of predecessors whose last successor is ``v`` is freed first, so the
    peak is ``max(L, L - freed + w(v))``. ``weights`` defaults to all ones; with ``pinned=m``
    (a source) ``m`` is computed first. Dijkstra over the order ideals (computed sets).
    """
    sink = single_sink(n, edges, max_vertices)
    w = [1] * n if weights is None else list(weights)
    if len(w) != n or any(not isinstance(x, int) or isinstance(x, bool) or x < 0 for x in w):
        raise ValueError("weights must be n non-negative integers")
    pre = [0] * n
    succ = [0] * n
    for u, v in edges:
        pre[v] |= 1 << u
        succ[u] |= 1 << v
    first = None
    if pinned is not None:
        if not isinstance(pinned, int) or isinstance(pinned, bool) or not 0 <= pinned < n:
            raise ValueError("pinned must be a vertex")
        if pre[pinned]:
            raise ValueError("a pinned vertex must be a source")
        first = pinned
    full = (1 << n) - 1

    def live_weight(done):
        total = 0
        for u in range(n):
            if done >> u & 1 and (succ[u] & ~done or u == sink):
                total += w[u]
        return total

    best = {0: 0}
    heap = [(0, 0)]
    while heap:
        peak, done = heapq.heappop(heap)
        if best.get(done) != peak:
            continue
        if done == full:
            return peak
        live = live_weight(done)
        for v in range(n):
            bit = 1 << v
            if done & bit or pre[v] & done != pre[v]:
                continue
            if first is not None and done == 0 and v != first:
                continue
            nxt = done | bit
            freed = sum(
                w[u] for u in range(n) if pre[v] >> u & 1 and not succ[u] & ~nxt and u != sink
            )
            step = max(live, live - freed + w[v]) if sliding else live + w[v]
            cand = max(peak, step)
            if cand < best.get(nxt, cand + 1):
                best[nxt] = cand
                heapq.heappush(heap, (cand, nxt))
    raise AssertionError("unreachable: the DAG has a topological order")


def residual_chain_dag(layers, path_length=1):
    """``x_{i+1} = x_i + f_i(x_i)`` with ``f_i`` a path of ``path_length`` vertices.

    Returns ``(n, edges)``; vertex 0 is ``x_0`` and the sink is ``x_layers``.
    """
    if layers < 1 or path_length < 1:
        raise ValueError("layers and path_length must be positive")
    edges = []
    count = 1
    x = 0
    for _ in range(layers):
        prev = x
        for _ in range(path_length):
            edges.append((prev, count))
            prev = count
            count += 1
        edges += [(x, count), (prev, count)]
        x = count
        count += 1
    return count, edges


def _transformer_blocks(layers, heads, norm, mlp):
    if layers < 1 or heads < 1:
        raise ValueError("layers and heads must be positive")
    edges = []
    count = 1

    def add(*parents):
        nonlocal count
        for p in parents:
            edges.append((p, count))
        count += 1
        return count - 1

    blocks = []
    x = 0
    for _ in range(layers):
        block = {"x": x}
        h = add(x) if norm else x
        block["h"] = h
        block["heads"] = []
        for _ in range(heads):
            q, k, v = add(h), add(h), add(h)
            block["heads"].append((q, k, v, add(q, k, v)))
        o = block["o"] = add(*(a for _, _, _, a in block["heads"]))
        y = block["y"] = add(x, o)
        if mlp:
            h2 = block["h2"] = add(y) if norm else y
            block["u"] = add(h2)
            block["g"] = add(block["u"])
            block["d"] = add(block["g"])
            x = block["z"] = add(y, block["d"])
        else:
            x = block["z"] = y
        blocks.append(block)
    return count, edges, blocks


def transformer_dag(layers, heads=1, norm=True, mlp=True):
    """Stacked pre-norm transformer blocks as a single-sink DAG (forward pass only).

    Block ``i`` maps ``x`` to ``z``: ``h = LN(x)``; per head ``j`` three vertices ``q_j, k_j,
    v_j`` (each reads ``h``) and ``a_j`` reading ``q_j, k_j, v_j``; ``o`` reads all ``a_j``;
    ``y = x + o``; ``h2 = LN(y)``, ``u``, ``g``, ``d`` a path ``h2 > u > g > d``; ``z = y + d``.
    ``norm=False`` removes ``h`` and ``h2`` (the heads read ``x`` and ``y``); ``mlp=False``
    removes the second half and ``z = y``. Vertex 0 is the input ``x_0``; returns ``(n, edges)``.
    With the defaults a block adds ``4 * heads + 8`` vertices.
    """
    n, edges, _ = _transformer_blocks(layers, heads, norm, mlp)
    return n, edges


def transformer_schedule(layers, heads=1, sliding=True):
    """The explicit schedule behind the upper bound of Theorem 3 (default blocks only).

    Returns ``moves`` for ``transformer_dag(layers, heads)`` with peak ``heads + 2`` pebbles if
    ``layers == 1`` and ``heads + 3`` otherwise (one more for ``sliding=False``, where each
    slide is replaced by a placement followed by a removal). Replay it with
    ``replay_schedule(..., max_vertices=...)``.
    """
    _, _, blocks = _transformer_blocks(layers, heads, True, True)
    moves = []

    def slide(u, v):
        moves.extend([("slide", u, v)] if sliding else [("place", v), ("remove", u)])

    def mlp_part(block):
        moves.append(("place", block["h2"]))
        slide(block["h2"], block["u"])
        slide(block["u"], block["g"])
        slide(block["g"], block["d"])
        slide(block["d"], block["z"])
        moves.append(("remove", block["y"]))

    if layers == 1:
        block = blocks[0]
        for q, k, v, a in block["heads"]:
            moves += [("place", block["x"])]
            slide(block["x"], block["h"])
            moves += [("place", q), ("place", k)]
            slide(block["h"], v)
            slide(q, a)
            moves += [("remove", k), ("remove", v)]
        moves.append(("place", block["x"]))
        slide(block["heads"][-1][3], block["o"])
        moves += [("remove", a) for _, _, _, a in block["heads"][:-1]]
        slide(block["o"], block["y"])
        moves.append(("remove", block["x"]))
        mlp_part(block)
        return moves
    moves.append(("place", 0))
    for block in blocks:
        for q, k, v, a in block["heads"]:
            moves += [("place", block["h"]), ("place", q), ("place", k)]
            slide(block["h"], v)
            slide(q, a)
            moves += [("remove", k), ("remove", v)]
        slide(block["heads"][-1][3], block["o"])
        moves += [("remove", a) for _, _, _, a in block["heads"][:-1]]
        slide(block["o"], block["y"])
        moves.append(("remove", block["x"]))
        mlp_part(block)
    return moves


def _sp_materialise(term):
    counter = [2]
    edges = set()

    def rec(t, s, e):
        if t[0] == "e":
            edges.add((s, e))
        elif t[0] == "s":
            mid = counter[0]
            counter[0] += 1
            rec(t[1], s, mid)
            rec(t[2], mid, e)
        else:
            rec(t[1], s, e)
            rec(t[2], s, e)

    rec(term, 0, 1)
    return counter[0], edges


def _topological_relabel(n, edges):
    preds = [[] for _ in range(n)]
    out = [[] for _ in range(n)]
    for u, v in edges:
        preds[v].append(u)
        out[u].append(v)
    indeg = [len(p) for p in preds]
    order = []
    stack = [v for v in range(n) if indeg[v] == 0]
    while stack:
        v = stack.pop()
        order.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    pos = {v: i for i, v in enumerate(order)}
    return sorted((pos[u], pos[v]) for u, v in edges)


def _isomorphic(n, edges_a, edges_b):
    """Exact isomorphism test of two DAGs with topologically numbered vertices."""
    if len(edges_a) != len(edges_b):
        return False
    pa = [[] for _ in range(n)]
    pb = [set() for _ in range(n)]
    for u, v in edges_a:
        pa[v].append(u)
    for u, v in edges_b:
        pb[v].add(u)
    sb = set(edges_b)
    out_a = [sum(1 for u, _ in edges_a if u == v) for v in range(n)]
    out_b = [sum(1 for u, _ in edges_b if u == v) for v in range(n)]

    def rec(i, image, used):
        if i == n:
            return True
        for c in range(n):
            if c in used or len(pa[i]) != len(pb[c]) or out_a[i] != out_b[c]:
                continue
            if all((image[u], c) in sb for u in pa[i]):
                image[i] = c
                if rec(i + 1, image, used | {c}):
                    return True
        return False

    return rec(0, [0] * n, frozenset())


def _invariant(n, edges):
    preds = [[] for _ in range(n)]
    succ = [[] for _ in range(n)]
    for u, v in edges:
        preds[v].append(u)
        succ[u].append(v)
    col = [(len(preds[v]), len(succ[v])) for v in range(n)]
    for _ in range(3):
        col = [
            (
                col[v],
                tuple(sorted(col[u] for u in preds[v])),
                tuple(sorted(col[w] for w in succ[v])),
            )
            for v in range(n)
        ]
    return tuple(sorted(repr(c) for c in col))


def series_parallel_dags(max_edges):
    """All two-terminal series-parallel DAGs built from at most ``max_edges`` edges.

    A term is one edge, a series composition (glue the sink of the first to the source of the
    second) or a parallel composition (glue both terminals). Repeated parallel edges collapse,
    so the result is a list of simple DAGs, one per isomorphism class that occurs, as
    ``(n, edges)`` with vertices numbered topologically (source 0, sink ``n - 1``). The class
    count grows quickly with ``max_edges``; 9 edges give 1397 classes (see the entry).
    """
    if not isinstance(max_edges, int) or isinstance(max_edges, bool) or max_edges < 1:
        raise ValueError("max_edges must be a positive integer")
    by_size = {1: [("e",)]}
    for m in range(2, max_edges + 1):
        terms = []
        for i in range(1, m):
            for a in by_size[i]:
                for b in by_size[m - i]:
                    terms.append(("s", a, b))
                    if i <= m - i:
                        terms.append(("p", a, b))
        by_size[m] = terms
    buckets = {}
    result = []
    for m in range(1, max_edges + 1):
        for term in by_size[m]:
            n, raw = _sp_materialise(term)
            edges = _topological_relabel(n, raw)
            key = (n, len(edges), _invariant(n, edges))
            if any(_isomorphic(n, edges, other) for other in buckets.get(key, ())):
                continue
            buckets.setdefault(key, []).append(edges)
            result.append((n, edges))
    return result
