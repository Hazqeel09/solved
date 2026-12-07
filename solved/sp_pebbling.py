"""Black pebbling with recomputation on two-terminal series-parallel DAGs: exact series reduction.

Companion code of ``results/sp-recompute-pebbling/PROOF.md``. Conventions are those of
``solved.dag_pebbling``: a DAG on vertices ``0..n-1`` is a list of edges ``(u, v)`` meaning that
``u`` is an immediate predecessor of ``v``; a run places pebbles on vertices whose predecessors
are all pebbled, removes pebbles and (with ``sliding=True``) slides a predecessor's pebble onto
a vertex; recomputation is allowed; the pebbling number ``p`` of a single-sink DAG is the least
peak number of pebbles over runs that put a pebble on the sink.

Contents.

* ``sp_trees`` / ``sp_dags``: every two-terminal series-parallel DAG with ``n`` vertices exactly
  once, from canonical decomposition trees (no isomorphism test is needed).
* ``cut_vertices`` and ``series_blocks``: the chain of series-irreducible blocks of a DAG.
* ``threshold_pebbling_number``: the *threshold game* of Theorem 1 of the manuscript, a pebble
  game on a DAG whose source ``m`` may be (re)placed only when the other pebbles number at most
  ``k - cost``.
* ``series_block_pebbling_number``: the exact algorithm of Theorem 2, which solves one threshold
  game per series-irreducible block instead of one game on the whole DAG.
* ``sequential_component_bound``: a *refuted* conjecture for parallel compositions, kept as a
  checked negative result (it is an upper bound that is not always tight).
"""

import itertools
from functools import lru_cache

from solved.dag_pebbling import single_sink

MAX_BLOCK_VERTICES = 22
MAX_DAG_VERTICES = 10_000

_EDGE = ("e",)


# ---------------------------------------------------------------------------------------------
# Canonical series-parallel decomposition trees
# ---------------------------------------------------------------------------------------------


@lru_cache(maxsize=None)
def _series(n):
    """Series nodes with ``n`` vertices: ordered children (at least two), none a series node."""
    out = []

    def rec(remaining, acc):
        if remaining == 0:
            if len(acc) >= 2:
                out.append(("s", tuple(acc)))
            return
        top = remaining + 1 if acc else remaining
        for size in range(2, top + 1):
            for child in _non_series(size):
                rec(remaining - (size - 1), (*acc, child))

    rec(n - 1, ())
    return tuple(out)


@lru_cache(maxsize=None)
def _parallel(n):
    """Parallel nodes with ``n`` vertices: a multiset (at least two) of non-parallel children,
    containing the single edge at most once (the DAG is simple)."""
    items = [(size, t) for size in range(2, n + 1) for t in _non_parallel(size)]
    out = []

    def rec(start, remaining, acc):
        if remaining == 0:
            if len(acc) >= 2:
                out.append(("p", tuple(items[i][1] for i in acc)))
            return
        for i in range(start, len(items)):
            cost = items[i][0] - 2
            if cost > remaining:
                continue
            if cost == 0:
                if i not in acc:
                    rec(i + 1, remaining, (*acc, i))
            else:
                rec(i, remaining - cost, (*acc, i))

    rec(0, n - 2, ())
    return tuple(out)


@lru_cache(maxsize=None)
def _non_series(n):
    return ((_EDGE,) if n == 2 else ()) + _parallel(n)


@lru_cache(maxsize=None)
def _non_parallel(n):
    return ((_EDGE,) if n == 2 else ()) + _series(n)


def sp_trees(n):
    """All canonical decomposition trees of two-terminal series-parallel DAGs on ``n`` vertices.

    A tree is ``("e",)``, ``("s", children)`` (an ordered chain of at least two non-series
    children glued at consecutive terminals) or ``("p", children)`` (a sorted multiset of at
    least two non-parallel children glued at both terminals, with at most one single edge).
    Distinct trees are non-isomorphic DAGs and every two-terminal series-parallel simple DAG
    arises, so the counts for ``n = 2, 3, ...`` are 1, 2, 8, 38, 208, 1220, 7592, 49006.
    """
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        raise ValueError("n must be an integer >= 2")
    return ((_EDGE,) if n == 2 else ()) + _series(n) + _parallel(n)


def sp_tree_dag(tree):
    """Materialise a tree as ``(n, edges)`` with vertices numbered topologically, source ``0``
    and sink ``n - 1``."""
    counter = [2]
    raw = []

    def rec(t, s, e):
        if t[0] == "e":
            raw.append((s, e))
        elif t[0] == "s":
            cur = s
            for i, child in enumerate(t[1]):
                if i == len(t[1]) - 1:
                    nxt = e
                else:
                    nxt = counter[0]
                    counter[0] += 1
                rec(child, cur, nxt)
                cur = nxt
        else:
            for child in t[1]:
                rec(child, s, e)

    rec(tree, 0, 1)
    n = counter[0]
    succ = [[] for _ in range(n)]
    indeg = [0] * n
    for u, v in raw:
        succ[u].append(v)
        indeg[v] += 1
    order = []
    stack = [0]
    while stack:
        v = stack.pop()
        order.append(v)
        for w in succ[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    pos = {v: i for i, v in enumerate(order)}
    return n, sorted((pos[u], pos[v]) for u, v in raw)


def sp_dags(n):
    """Every two-terminal series-parallel simple DAG on ``n`` vertices, once, as ``(n, edges)``."""
    return [sp_tree_dag(t) for t in sp_trees(n)]


# ---------------------------------------------------------------------------------------------
# The game
# ---------------------------------------------------------------------------------------------


def _popcount(x):
    return bin(x).count("1")


def _min_peak(n, pre, target, sliding, special=None, start=0):
    """Least ``k`` such that a configuration containing the vertex set ``target`` (a bitmask) is
    reachable from the empty configuration by a run with at most ``k`` pebbles throughout.

    ``special = (m, cost)`` makes the source ``m`` a *threshold source*: ``m`` may be placed on
    a configuration ``C`` (with ``m`` absent) only if ``|C| + cost <= k``. ``special=None`` is the
    ordinary game. Exhaustive depth-first search over the configurations of at most ``k`` pebbles.
    """
    if special is not None:
        m, cost = special
        if pre[m]:
            raise ValueError("the threshold vertex must be a source")
    else:
        m, cost = -1, 0
    upper = n + cost
    for k in range(max(1, _popcount(start)), upper + 1):
        seen = {start}
        stack = [start]
        while stack:
            cfg = stack.pop()
            if cfg & target == target:
                return k
            size = _popcount(cfg)
            moves = []
            rest = cfg
            while rest:
                low = rest & -rest
                rest ^= low
                moves.append(cfg ^ low)
            for v in range(n):
                bit = 1 << v
                if cfg & bit or pre[v] & cfg != pre[v]:
                    continue
                if v == m:
                    if size + cost <= k and size + 1 <= k:
                        moves.append(cfg | bit)
                    continue
                if size < k:
                    moves.append(cfg | bit)
                if sliding:
                    preds = pre[v]
                    while preds:
                        low = preds & -preds
                        preds ^= low
                        moves.append((cfg | bit) & ~low)
            for nxt in moves:
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
    raise AssertionError("unreachable: enough pebbles always suffice")


def _pre_masks(n, edges):
    pre = [0] * n
    for u, v in edges:
        pre[v] |= 1 << u
    return pre


def threshold_pebbling_number(n, edges, source, cost, sliding=False):
    """Least peak of the threshold game on a single-sink DAG (the quantity ``T`` of Theorem 1).

    The DAG must have ``source`` as a source vertex. The game is the usual black pebble game
    (sliding optional, recomputation allowed) except that ``source`` may be placed only while the
    other pebbles number at most ``k - cost``, where ``k`` is the peak being tested. With
    ``cost = 0`` this is the ordinary pebbling number. A run must put a pebble on the sink.
    """
    sink = single_sink(n, edges, MAX_BLOCK_VERTICES)
    if not isinstance(cost, int) or isinstance(cost, bool) or cost < 0:
        raise ValueError("cost must be a non-negative integer")
    if not isinstance(source, int) or isinstance(source, bool) or not 0 <= source < n:
        raise ValueError("source must be a vertex")
    pre = _pre_masks(n, edges)
    if pre[source]:
        raise ValueError("source must have no predecessors")
    return _min_peak(n, pre, 1 << sink, sliding, special=(source, cost))


def pebbling_number_exact(n, edges, sliding=False, max_vertices=MAX_BLOCK_VERTICES):
    """Exhaustive pebbling number of a single-sink DAG (independent of ``dag_pebbling``'s search
    only in implementation; the series reduction tests compare against both)."""
    sink = single_sink(n, edges, max_vertices)
    return _min_peak(n, _pre_masks(n, edges), 1 << sink, sliding)


# ---------------------------------------------------------------------------------------------
# Cut vertices, blocks and the exact series-block algorithm
# ---------------------------------------------------------------------------------------------


def _closures(n, edges):
    pre = _pre_masks(n, edges)
    succ = [0] * n
    for u, v in edges:
        succ[u] |= 1 << v
    anc = [0] * n
    done = [False] * n

    def get_anc(v):
        if not done[v]:
            mask = 0
            for u in range(n):
                if pre[v] >> u & 1:
                    mask |= 1 << u | get_anc(u)
            anc[v] = mask
            done[v] = True
        return anc[v]

    for v in range(n):
        get_anc(v)
    desc = [0] * n
    for v in range(n):
        for u in range(n):
            if anc[v] >> u & 1:
                desc[u] |= 1 << v
    return pre, succ, anc, desc


def cut_vertices(n, edges, max_vertices=MAX_DAG_VERTICES):
    """Cut vertices of a single-sink DAG in the sense of the manuscript, in series order.

    ``m`` (not the sink) is a cut vertex when every vertex is an ancestor of ``m``, ``m`` itself
    or a descendant of ``m``, and no ancestor of ``m`` has a successor that is a descendant of
    ``m``.
    """
    sink = single_sink(n, edges, max_vertices)
    _, succ, anc, desc = _closures(n, edges)
    full = (1 << n) - 1
    found = []
    for m in range(n):
        if m == sink:
            continue
        if anc[m] | desc[m] | (1 << m) != full:
            continue
        if any(succ[u] & desc[m] for u in range(n) if anc[m] >> u & 1):
            continue
        found.append(m)
    found.sort(key=lambda m: _popcount(anc[m]))
    return found


def _induced(vertices, edges):
    """Relabel an induced subgraph; returns ``(n', edges', old->new map)``."""
    order = sorted(vertices)
    index = {v: i for i, v in enumerate(order)}
    sub = [(index[u], index[v]) for u, v in edges if u in index and v in index]
    return len(order), sub, index


def series_blocks(n, edges):
    """The chain of series-irreducible blocks of a single-sink DAG.

    Returns ``(cuts, blocks)`` with ``cuts`` the cut vertices in series order and ``blocks`` the
    list of ``(vertices, source)`` pairs: the first block is ``{m_1} union anc(m_1)`` (``source``
    is ``None``), then the vertices between consecutive cut vertices, then ``{m_r} union
    desc(m_r)``; ``source`` is the cut vertex the block starts at. With no cut vertex there is
    one block, the whole DAG.
    """
    cuts = cut_vertices(n, edges)
    if not cuts:
        return [], [(frozenset(range(n)), None)]
    _, _, anc, desc = _closures(n, edges)

    def bits(mask):
        return {v for v in range(n) if mask >> v & 1}

    blocks = [(frozenset(bits(anc[cuts[0]] | 1 << cuts[0])), None)]
    for a, b in zip(cuts, cuts[1:], strict=False):
        mid = (desc[a] | 1 << a) & (anc[b] | 1 << b)
        blocks.append((frozenset(bits(mid)), a))
    blocks.append((frozenset(bits(desc[cuts[-1]] | 1 << cuts[-1])), cuts[-1]))
    return cuts, blocks


def series_block_pebbling_number(n, edges, sliding=False, max_block=MAX_BLOCK_VERTICES):
    """Exact pebbling number of a single-sink DAG from one threshold game per block (Theorem 2).

    With cut vertices ``m_1 < ... < m_r`` and blocks ``B_1, ..., B_{r+1}`` (see
    ``series_blocks``) put ``c_1 = p(B_1)`` and ``c_{i+1} = T(B_{i+1}; m_i, c_i)``; then
    ``p(G) = c_{r+1}``. The cost is exponential only in the largest block, so a DAG made of a
    long series chain of small blocks is solved in time linear in the chain length.
    """
    single_sink(n, edges, MAX_DAG_VERTICES)
    _, blocks = series_blocks(n, edges)
    value = None
    for vertices, source in blocks:
        if len(vertices) > max_block:
            raise ValueError(
                f"a series-irreducible block has {len(vertices)} > {max_block} vertices"
            )
        size, sub, index = _induced(vertices, edges)
        pre = _pre_masks(size, sub)
        target = 1 << _block_sink(size, sub)
        special = None if source is None else (index[source], value)
        value = _min_peak(size, pre, target, sliding, special=special)
    return value


def _block_sink(size, sub):
    has_out = {u for u, _ in sub}
    sinks = [v for v in range(size) if v not in has_out]
    if len(sinks) != 1:
        raise AssertionError("a block of a single-sink DAG has one sink")
    return sinks[0]


# ---------------------------------------------------------------------------------------------
# A refuted conjecture for parallel compositions (negative result)
# ---------------------------------------------------------------------------------------------


def sequential_component_bound(tree, sliding=True):
    """Upper bound for a parallel composition from finishing its components one at a time.

    For a tree whose root is a parallel node, let ``P_i`` be the set of predecessors of the sink
    inside component ``i``, ``d_i`` the least peak that puts pebbles on all of ``P_i`` (from the
    empty configuration, the source recomputed freely) and ``e_i = |P_i|``. Finishing the
    components in an order and keeping each ``P_i`` costs ``max_i (sum_{j before i} e_j + d_i)``,
    and the sink then needs ``sum e_j`` (plus one for the direct edge ``source > sink`` if
    present). The bound is the minimum over orders. It is a valid upper bound (a run exists) and
    it matches the exact value on all but a few of the small parallel compositions, but not
    always: the exact optimum may keep a *smaller* summary of a component and rebuild the rest
    just in time. ``tests/test_sp_pebbling.py`` records the exceptions.
    """
    if tree[0] != "p":
        raise ValueError("the root of the tree must be a parallel node")
    has_edge = any(child == _EDGE for child in tree[1])
    items = []
    for child in tree[1]:
        if child == _EDGE:
            continue
        n, edges = sp_tree_dag(child)
        sink = n - 1
        pre = _pre_masks(n, edges)
        preds = pre[sink]
        inner = _min_peak(n - 1, pre[: n - 1], preds, sliding)
        items.append((inner, _popcount(preds)))
    best = None
    for perm in itertools.permutations(items):
        held = 0
        peak = 0
        for d, e in perm:
            peak = max(peak, held + d)
            held += e
        best = peak if best is None else min(best, peak)
    return max(sum(e for _, e in items) + (1 if has_edge else 0), best)


def two_phase_component_bound(tree, sliding=True):
    """Upper bound for a parallel composition with a two-stage retention of each component.

    Like ``sequential_component_bound`` but each component ``i`` first builds a retained subset
    ``R_i`` of its sink predecessors ``P_i`` (stage one, components in some order, from the empty
    configuration) and later extends ``R_i`` to ``P_i`` (stage two, components in some order,
    starting from the configuration ``R_i``); the other components' pebbles are held throughout.
    The bound is the minimum over the subsets and the two orders. It repairs all but two of the
    graphs on which ``sequential_component_bound`` is not tight up to nine vertices (and is again
    an upper bound), so a fixed number of stages does not seem to suffice.
    """
    if tree[0] != "p":
        raise ValueError("the root of the tree must be a parallel node")
    has_edge = any(child == _EDGE for child in tree[1])
    data = []
    for child in tree[1]:
        if child == _EDGE:
            continue
        n, edges = sp_tree_dag(child)
        pre = _pre_masks(n, edges)[: n - 1]
        preds = _pre_masks(n, edges)[n - 1]
        options = []
        subset = preds
        while True:
            first = _min_peak(n - 1, pre, subset, sliding) if subset else 0
            second = _min_peak(n - 1, pre, preds, sliding, start=subset)
            options.append((_popcount(subset), first, _popcount(preds), second))
            if subset == 0:
                break
            subset = (subset - 1) & preds
        data.append(options)
    count = len(data)
    best = None
    for choice in itertools.product(*data):
        for first_order in itertools.permutations(range(count)):
            held = 0
            peak = 0
            for i in first_order:
                kept, first, _, _ = choice[i]
                peak = max(peak, held + first)
                held += kept
            for second_order in itertools.permutations(range(count)):
                now = held
                top = peak
                for i in second_order:
                    kept, _, full, second = choice[i]
                    top = max(top, now - kept + second)
                    now += full - kept
                best = top if best is None else min(best, top)
    total = sum(options[0][2] for options in data) + (1 if has_edge else 0)
    return max(best, total)
