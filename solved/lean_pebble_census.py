"""Certificate data for the series-parallel census of ``transformer-dag-pebbling`` (Result 5).

The census lists the isomorphism classes of two-terminal series-parallel DAGs built from at most
nine edges (``solved.dag_pebbling.series_parallel_dags``). For every class, in both game
conventions (sliding and not), this module emits exact witnesses for

* the recompute number ``p`` (sink pebbling number, Lean: ``pebblingNumber``): an explicit schedule
  of peak ``p`` and, for the lower bound, the set of all configurations reachable with at most
  ``p - 1`` pebbles, which is closed under the moves and avoids the sink;
* the one-shot number ``pi`` (Lean: ``oneShotNumber`` with unit weights): a topological order of cost
  ``pi`` and the set of all order ideals reachable with step cost at most ``pi - 1``.

Configurations and ideals are bitmasks over the vertices ``0 .. n - 1`` (vertices are numbered
topologically, so ``0`` is the source and ``n - 1`` the sink); a set of masks is one natural number
whose bit ``c`` says that mask ``c`` belongs to the set. Lean (``Census.lean``) re-checks every
witness against ``Reach`` and ``OrderOK``; nothing here is trusted. The helpers
``check_*`` are an independent Python mirror of the Lean checkers, used by the tests.

Run ``python -m scripts.lean_pebble_census`` to write the Lean data module, ``--check`` to verify it
is current.
"""

from __future__ import annotations

from collections import defaultdict, deque

from solved.dag_pebbling import _invariant, series_parallel_dags

MAX_EDGES = 9
CHUNK = 25  # records per generated Lean piece (keeps each kernel check small)
UNIT = 50  # pairs (A, B) per generated glueing-check unit

Moves = list[int]


# ---------------------------------------------------------------------------------------------
# Graph encoding
# ---------------------------------------------------------------------------------------------


def pre_masks(n: int, edges) -> list[int]:
    """``pre[v]`` is the bitmask of the immediate predecessors of ``v``."""
    pre = [0] * n
    for u, v in edges:
        pre[v] |= 1 << u
    return pre


def succ_masks(n: int, pre: list[int]) -> list[int]:
    out = [0] * n
    for v in range(n):
        for u in range(n):
            if pre[v] >> u & 1:
                out[u] |= 1 << v
    return out


def popcount(x: int) -> int:
    return bin(x).count("1")


def encode_move(kind: str, a: int, b: int = 0) -> int:
    """Move codes (decoded by ``Census.stepM``): place v = 3v, remove v = 3v + 1, slide u>v = 3(16u + v) + 2."""
    if kind == "place":
        return 3 * a
    if kind == "remove":
        return 3 * a + 1
    return 3 * (16 * a + b) + 2


def mask_set(members) -> int:
    out = 0
    for c in members:
        out |= 1 << c
    return out


# ---------------------------------------------------------------------------------------------
# Recompute game
# ---------------------------------------------------------------------------------------------


def pebble_moves(n: int, pre: list[int], sl: bool, k: int, cfg: int):
    """Legal successors ``(mask, code)`` of a configuration with peak at most ``k``."""
    size = popcount(cfg)
    for v in range(n):
        bit = 1 << v
        if cfg & bit:
            yield cfg ^ bit, encode_move("remove", v)
        elif pre[v] & cfg == pre[v]:
            if size + 1 <= k:
                yield cfg | bit, encode_move("place", v)
            if sl:
                for u in range(n):
                    if pre[v] >> u & 1:
                        yield (cfg | bit) ^ (1 << u), encode_move("slide", u, v)


def pebble_reach(n: int, pre: list[int], sl: bool, k: int):
    """All configurations reachable from the empty one with at most ``k`` pebbles, with parents."""
    parent = {0: None}
    queue = deque([0])
    while queue:
        cfg = queue.popleft()
        for nxt, code in pebble_moves(n, pre, sl, k, cfg):
            if nxt not in parent:
                parent[nxt] = (cfg, code)
                queue.append(nxt)
    return parent


def recompute_certificate(n: int, pre: list[int], sl: bool):
    """``(p, schedule, lower)``: the least peak, a schedule of that peak reaching the sink, and
    the bitset of configurations reachable with ``p - 1`` pebbles (none contains the sink)."""
    sink = 1 << (n - 1)
    k = 0
    while True:
        parent = pebble_reach(n, pre, sl, k)
        hits = [c for c in parent if c & sink]
        if hits:
            break
        lower = mask_set(parent)
        k += 1
    cfg = hits[0]
    moves: Moves = []
    while parent[cfg] is not None:
        cfg, code = parent[cfg]
        moves.append(code)
    return k, moves[::-1], lower


# ---------------------------------------------------------------------------------------------
# One-shot model (unit weights)
# ---------------------------------------------------------------------------------------------


def live_mask(n: int, pre: list[int], done: int) -> int:
    """Computed vertices that are the sink or have a successor not yet computed."""
    out = 1 << (n - 1)
    for z in range(n):
        if not done >> z & 1:
            out |= pre[z]
    return done & out


def freed_mask(n: int, pre: list[int], done: int, v: int) -> int:
    """Predecessors of ``v`` (not the sink) all of whose successors lie in ``done + {v}``."""
    nxt = done | 1 << v
    blocked = 0
    for z in range(n):
        if not nxt >> z & 1:
            blocked |= pre[z]
    return pre[v] & ~blocked & ~(1 << (n - 1)) & ((1 << n) - 1)


def step_cost(n: int, pre: list[int], sl: bool, done: int, v: int) -> int:
    """Mirror of ``stepCost`` with unit weights."""
    live = popcount(live_mask(n, pre, done))
    if sl:
        return max(live, live - popcount(freed_mask(n, pre, done, v)) + 1)
    return live + 1


def oneshot_reach(n: int, pre: list[int], sl: bool, k: int):
    """All order ideals reachable with every step costing at most ``k``, with parents."""
    parent = {0: None}
    queue = deque([0])
    while queue:
        done = queue.popleft()
        for v in range(n):
            if done >> v & 1 or pre[v] & done != pre[v]:
                continue
            if step_cost(n, pre, sl, done, v) > k:
                continue
            nxt = done | 1 << v
            if nxt not in parent:
                parent[nxt] = (done, v)
                queue.append(nxt)
    return parent


def oneshot_certificate(n: int, pre: list[int], sl: bool):
    """``(pi, order, lower)`` as for ``recompute_certificate``."""
    full = (1 << n) - 1
    k = 0
    while True:
        parent = oneshot_reach(n, pre, sl, k)
        if full in parent:
            break
        lower = mask_set(parent)
        k += 1
    order, cfg = [], full
    while parent[cfg] is not None:
        cfg, v = parent[cfg]
        order.append(v)
    return k, order[::-1], lower


# ---------------------------------------------------------------------------------------------
# Python mirror of the Lean checkers
# ---------------------------------------------------------------------------------------------


def check_schedule(n: int, pre: list[int], sl: bool, k: int, moves: Moves) -> bool:
    """Replay a schedule: legal moves, at most ``k`` pebbles, sink pebbled at the end."""
    cfg = 0
    for code in moves:
        kind, a = code % 3, code // 3
        if kind == 0:
            if a >= n or cfg >> a & 1 or pre[a] & cfg != pre[a] or popcount(cfg) + 1 > k:
                return False
            cfg |= 1 << a
        elif kind == 1:
            if a >= n or not cfg >> a & 1:
                return False
            cfg ^= 1 << a
        else:
            u, v = a // 16, a % 16
            ok = sl and v < n and u < n and pre[v] >> u & 1
            if not ok or cfg >> v & 1 or pre[v] & cfg != pre[v]:
                return False
            cfg = (cfg | 1 << v) ^ (1 << u)
    return bool(cfg >> (n - 1) & 1)


def check_closed(n: int, pre: list[int], sl: bool, k: int, members: int) -> bool:
    """The set is closed under the moves of peak ``k``, contains the empty configuration and avoids the sink."""
    if not members & 1:
        return False
    for cfg in range(1 << n):
        if not members >> cfg & 1:
            continue
        if cfg >> (n - 1) & 1:
            return False
        for nxt, _ in pebble_moves(n, pre, sl, k, cfg):
            if not members >> nxt & 1:
                return False
    return True


def check_order(n: int, pre: list[int], sl: bool, k: int, order: list[int]) -> bool:
    done = 0
    for v in order:
        if v >= n or done >> v & 1 or pre[v] & done != pre[v] or step_cost(n, pre, sl, done, v) > k:
            return False
        done |= 1 << v
    return done == (1 << n) - 1


def check_ideals(n: int, pre: list[int], sl: bool, k: int, members: int) -> bool:
    """Closed under legal one-shot extensions of cost at most ``k``, contains the empty set, avoids the full set."""
    full = (1 << n) - 1
    if not members & 1 or members >> full & 1:
        return False
    for done in range(1 << n):
        if not members >> done & 1:
            continue
        for v in range(n):
            if done >> v & 1 or pre[v] & done != pre[v]:
                continue
            if step_cost(n, pre, sl, done, v) <= k and not members >> (done | 1 << v) & 1:
                return False
    return True


# ---------------------------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------------------------


def census_graphs() -> list[tuple[int, list[tuple[int, int]]]]:
    """The census graphs ``(n, edges)``, stably sorted by edge count."""
    return sorted(series_parallel_dags(MAX_EDGES), key=lambda g: (len(g[1]), inv_key(*g)))


def census(graphs=None) -> list[tuple]:
    """Census records ``(n, pre, edges, [certificate for sliding, certificate without sliding])``."""
    out = []
    for n, edges in census_graphs() if graphs is None else graphs:
        pre = pre_masks(n, edges)
        certs = []
        for sl in (True, False):
            p, sched, low_p = recompute_certificate(n, pre, sl)
            pi, order, low_pi = oneshot_certificate(n, pre, sl)
            certs.append((p, sched, low_p, pi, order, low_pi))
        out.append((n, pre, [tuple(e) for e in edges], certs))
    return out


# ---------------------------------------------------------------------------------------------
# Completeness: series and parallel compositions of census graphs are census graphs
# ---------------------------------------------------------------------------------------------


def compose(a, b, series: bool):
    """Glue ``a`` and ``b`` (graphs ``(n, edges)`` with source 0 and sink n - 1).

    Returns ``(n, edges, f, g)``: the composite has ``n`` vertices; ``f[x]`` and ``g[y]`` are the images of the
    vertices of ``a`` and ``b``. Series identifies the sink of ``a`` with the source of ``b``; parallel
    identifies both terminals (duplicate edges collapse).
    """
    na, ea = a
    nb, eb = b
    f = list(range(na))
    if series:
        g = [na - 1] + [na - 1 + y for y in range(1, nb)]
        n = na + nb - 1
    else:
        g = [0] + [na + y - 1 for y in range(1, nb - 1)] + [na - 1]
        n = na + nb - 2
    edges = {(f[u], f[v]) for u, v in ea} | {(g[u], g[v]) for u, v in eb}
    return n, sorted(edges), f, g


def _topo_order(n, edges):
    preds = [[] for _ in range(n)]
    out = [[] for _ in range(n)]
    for u, v in edges:
        preds[v].append(u)
        out[u].append(v)
    indeg = [len(p) for p in preds]
    stack = [v for v in range(n) if indeg[v] == 0]
    order = []
    while stack:
        v = stack.pop()
        order.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    return order


def find_iso(n, edges, m, other):
    """An isomorphism ``phi`` (list, vertex of the first graph -> vertex of the second) or ``None``."""
    if n != m or len(edges) != len(other):
        return None
    pa = [[] for _ in range(n)]
    pb = [set() for _ in range(n)]
    for u, v in edges:
        pa[v].append(u)
    for u, v in other:
        pb[v].add(u)
    sb = set(other)
    out_a = [0] * n
    out_b = [0] * n
    for u, _ in edges:
        out_a[u] += 1
    for u, _ in other:
        out_b[u] += 1
    order = _topo_order(n, edges)
    image: dict[int, int] = {}

    def rec(i, used):
        if i == n:
            return True
        v = order[i]
        for c in range(n):
            if c in used or len(pa[v]) != len(pb[c]) or out_a[v] != out_b[c]:
                continue
            if all((image[u], c) in sb for u in pa[v]):
                image[v] = c
                if rec(i + 1, used | {c}):
                    return True
                del image[v]
        return False

    return [image[v] for v in range(n)] if rec(0, frozenset()) else None


def bucket_layout(graphs):
    """``(edge count, index in its bucket)`` of every graph of the sorted census."""
    counts = defaultdict(int)
    out = []
    for _, edges in graphs:
        out.append((len(edges), counts[len(edges)]))
        counts[len(edges)] += 1
    return out


def closure_rows(graphs):
    """For ``a = 1..8`` and every graph ``A`` with ``a`` edges: the witnesses for every graph ``B`` with at most
    ``9 - a`` edges (in census order), a series and a parallel one each, as
    ``(edge count of C, index of C in its bucket, f, g)``.
    """
    layout = bucket_layout(graphs)
    keys = defaultdict(list)
    for idx, (n, edges) in enumerate(graphs):
        keys[(n, len(edges), _invariant(n, edges))].append(idx)
    rows = {a: [] for a in range(1, MAX_EDGES)}
    for ia, a in enumerate(graphs):
        ea = len(a[1])
        if ea >= MAX_EDGES:
            continue
        row = []
        for b in graphs:
            if len(b[1]) > MAX_EDGES - ea:
                continue
            for series in (True, False):
                n, edges, f, g = compose(a, b, series)
                order = _topo_order(n, edges)
                pos = {v: i for i, v in enumerate(order)}
                relabelled = sorted((pos[u], pos[v]) for u, v in edges)
                for ic in keys.get((n, len(edges), _invariant(n, relabelled)), ()):
                    phi = find_iso(n, edges, graphs[ic][0], graphs[ic][1])
                    if phi is not None:
                        row.append((*layout[ic], [phi[x] for x in f], [phi[y] for y in g]))
                        break
                else:
                    raise AssertionError("composition of census graphs is not in the census")
        rows[ea].append(row)
    return rows


def glue_valid(a, b, c, f, g, series: bool) -> bool:
    """Python mirror of ``GlueChk`` (``CensusComplete.lean``)."""
    na, ea = a
    nb, eb = b
    nc, ec = c
    if len(f) != na or len(g) != nb or len(set(f)) != na or len(set(g)) != nb:
        return False
    if not all(0 <= z < nc for z in f + g) or set(f) | set(g) != set(range(nc)):
        return False
    for x in range(na):
        for y in range(nb):
            if series:
                ident = x == na - 1 and y == 0
            else:
                ident = (x == 0 and y == 0) or (x == na - 1 and y == nb - 1)
            if (f[x] == g[y]) != ident:
                return False
    ends = (f[0] == 0 and g[nb - 1] == nc - 1) if series else (f[0] == 0 and f[na - 1] == nc - 1)
    image = {(f[u], f[v]) for u, v in ea} | {(g[u], g[v]) for u, v in eb}
    return ends and image == set(map(tuple, ec))


def derivations(graphs, rows):
    """One term derivation per census graph, in census order.

    ``(series, a_edges, a_idx, b_edges, b_idx, f, g)``: the graph is the series (or parallel) glueing of the
    graph number ``a_idx`` of bucket ``a_edges`` and the graph ``b_idx`` of bucket ``b_edges`` with exactly
    as many edges as the two parts together (no collapse), so the term has as many leaves as the graph has
    edges. A single edge has the placeholder ``(True, 0, 0, 0, 0, [], [])``.
    """
    layout = bucket_layout(graphs)
    where = {key: i for i, key in enumerate(layout)}
    found = {}
    for a in range(1, MAX_EDGES):
        sources = [i for i, g in enumerate(graphs) if len(g[1]) == a]
        partners = [i for i, g in enumerate(graphs) if len(g[1]) <= MAX_EDGES - a]
        for ia, row in zip(sources, rows[a]):
            k = 0
            for ib in partners:
                for series in (True, False):
                    e_c, idx, f, g = row[k]
                    k += 1
                    if e_c == a + len(graphs[ib][1]):
                        found.setdefault(
                            where[(e_c, idx)], (series, *layout[ia], *layout[ib], f, g)
                        )
    out = []
    for i, (_, edges) in enumerate(graphs):
        if len(edges) == 1:
            out.append((True, 0, 0, 0, 0, [], []))
        elif i in found:
            out.append(found[i])
        else:
            raise AssertionError("graph without a derivation")
    return out


def pair(a: int, b: int) -> int:
    """``Nat.pair``."""
    return b * b + a if a < b else a * a + a + b


def inv_key(n: int, edges) -> int:
    """Isomorphism invariant of a two-terminal graph (source 0, sink n - 1); mirror of ``Distinct.key``.

    Three rounds of colour refinement with colours summed over in- and out-neighbours, then the vertex count,
    the edge count, the sum of the colours and the colours of the terminals, combined with ``Nat.pair``.
    """

    def s_in(col, v):
        return sum(col[u] for u, w in edges if w == v)

    def s_out(col, v):
        return sum(col[w] for u, w in edges if u == v)

    ones = [1] * n
    col = ones
    for _ in range(3):
        col = [pair(pair(col[v], s_in(col, v)), s_out(col, v)) for v in range(n)]
    edge_count = sum(s_in(ones, v) for v in range(n))
    key = pair(pair(pair(n, edge_count), sum(col)), col[0])
    return pair(key, col[n - 1])


# ---------------------------------------------------------------------------------------------
# Python mirror helpers and rendering
# ---------------------------------------------------------------------------------------------


def nat_list(xs) -> str:
    return "[" + ",".join(str(x) for x in xs) + "]"


def render_cert(cert) -> str:
    p, sched, low_p, pi, order, low_pi = cert
    return f"⟨{p},{nat_list(sched)},{hex(low_p)},{pi},{nat_list(order)},{hex(low_pi)}⟩"


def render_record(rec) -> str:
    n, pre, edges, certs = rec
    es = "[" + ",".join(f"({u},{v})" for u, v in edges) + "]"
    return f"⟨{n},{nat_list(pre)},{es},{render_cert(certs[0])},{render_cert(certs[1])}⟩"


HEADER = """/-
Generated by `python -m scripts.lean_pebble_census` (solved/lean_pebble_census.py). Do not edit by hand.
Untrusted witness data for `Formal.Stats.TransformerPebbling.Census`: the 1397 isomorphism classes
of two-terminal series-parallel DAGs with at most nine edges, one record per class, sorted by the
number of edges and split into buckets `bkt1, ..., bkt9` (by edge count) and pieces of at most
25 records. `pre` lists the predecessor bitmask of every vertex (vertices are numbered topologically,
the sink is `n - 1`) and `edges` the edge list. For each of the sliding and the non-sliding game a `Cert`
holds the recompute number `p` with a schedule and the bitset `lowP` of all configurations reachable with
at most `p - 1` pebbles, and the one-shot number `pi` with an order and the bitset `lowPi` of all order
ideals reachable with step cost at most `pi - 1`. Lean checks every one of them.
-/
import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic

namespace Formal.Stats.TransformerPebbling.CensusData

/-- Witnesses for one game convention. -/
structure Cert where
  p : ℕ
  sched : List ℕ
  lowP : ℕ
  pi : ℕ
  order : List ℕ
  lowPi : ℕ

/-- One isomorphism class. -/
structure Rec where
  n : ℕ
  pre : List ℕ
  edges : List (ℕ × ℕ)
  sl : Cert
  nosl : Cert
"""


def pieces(records):
    """Pieces ``(edge count, piece index, records)`` of at most ``CHUNK`` records per bucket."""
    by_edges = defaultdict(list)
    for r in records:
        by_edges[len(r[2])].append(r)
    out = []
    for e in sorted(by_edges):
        recs = by_edges[e]
        for k in range(0, len(recs), CHUNK):
            out.append((e, k // CHUNK, recs[k : k + CHUNK]))
    return out


def render(records=None) -> str:
    records = census() if records is None else records
    parts = [HEADER]
    names = defaultdict(list)
    allnames = []
    for e, k, recs in pieces(records):
        body = ",\n  ".join(render_record(r) for r in recs)
        parts.append(f"noncomputable def bkt{e}_{k} : List Rec := [\n  {body}]\n")
        names[e].append(f"bkt{e}_{k}")
        allnames.append(f"bkt{e}_{k}")
    for e in sorted(names):
        parts.append(f"noncomputable def bkt{e} : List Rec := {' ++ '.join(names[e])}\n")
    allb = " ++ ".join(f"bkt{e}" for e in sorted(names))
    parts.append(f"/-- The whole census. -/\nnoncomputable def census : List Rec := {allb}\n")
    parts.append(
        f"/-- The pieces of the census. -/\nnoncomputable def pieces : List (List Rec) := [{', '.join(allnames)}]\n"
    )
    unfold = ", ".join(f"bkt{e}" for e in sorted(names))
    parts.append(
        "/-- The census is the concatenation of its pieces. -/\n"
        "theorem census_eq : census = pieces.flatten := by\n"
        f"  simp only [census, {unfold}, pieces, List.flatten_cons, List.flatten_nil,\n"
        "    List.append_nil, List.append_assoc]\n"
    )
    parts.append("end Formal.Stats.TransformerPebbling.CensusData\n")
    return "\n".join(parts)


HEADER_GLUE = """/-
Generated by `python -m scripts.lean_pebble_census` (solved/lean_pebble_census.py). Do not edit by hand.
Untrusted witness data for `CensusGlue`, `CensusRows`, `CensusDers` and `CensusKeys`. `ks{e}_{k}` holds the\nisomorphism-invariant keys (`Complete.key`) of the graphs of the piece, in increasing order within a bucket. `dr{e}_{k}` holds one term derivation
per graph of the piece `bkt{e}_{k}`. For every graph `A` of the piece `bkt{a}_{k}` and every graph `B` with
at most `9 - a` edges (the list `bsFor a`, in census order), the tiles `tl{a}_{k}` give, for a segment of
`bsFor a`, the series witness and then the parallel witness `⟨eC, idx, f, g⟩` for each `B` of the segment:
the composite is isomorphic to the graph number `idx` of bucket `eC`, and `f`, `g` are the images of the
vertices of `A` and `B` in it. Lean checks every one of them.
-/
import Formal.Stats.TransformerPebbling.CensusData

namespace Formal.Stats.TransformerPebbling.CensusGlueData

/-- A composition witness. -/
structure Wit where
  eC : ℕ
  idx : ℕ
  f : List ℕ
  g : List ℕ

/-- A term derivation of a census graph: the series (`sr = true`) or parallel glueing of the graph number
`ia` of bucket `ea` and the graph number `ib` of bucket `eb`, with witnesses `f`, `g`. A single edge has
`ea = 0`. -/
structure Der where
  sr : Bool
  ea : ℕ
  ia : ℕ
  eb : ℕ
  ib : ℕ
  f : List ℕ
  g : List ℕ
"""


def render_wit(w) -> str:
    ec, ix, f, g = w
    return f"⟨{ec},{ix},{nat_list(f)},{nat_list(g)}⟩"


def render_der(d) -> str:
    sr, ea, ia, eb, ib, f, g = d
    return f"⟨{'true' if sr else 'false'},{ea},{ia},{eb},{ib},{nat_list(f)},{nat_list(g)}⟩"


def row_layout(graphs):
    """The tiles of the closure check: ``{(a, k): [(start, length), ...]}`` over the pieces of buckets ``1..8``."""
    by_edges = defaultdict(int)
    for _, edges in graphs:
        by_edges[len(edges)] += 1
    out = {}
    for a in range(1, MAX_EDGES):
        partners = sum(by_edges[b] for b in range(1, MAX_EDGES - a + 1))
        for k in range(0, by_edges[a], CHUNK):
            size = min(CHUNK, by_edges[a] - k)
            step = max(1, UNIT // size)
            out[(a, k // CHUNK)] = [(s, min(step, partners - s)) for s in range(0, partners, step)]
    return out


def render_glue(graphs=None) -> str:
    graphs = census_graphs() if graphs is None else graphs
    rows = closure_rows(graphs)
    layout = row_layout(graphs)
    parts = [HEADER_GLUE]
    for (a, k), tiles in layout.items():
        sub = rows[a][k * CHUNK : (k + 1) * CHUNK]
        names = []
        for t, (s, ln) in enumerate(tiles):
            body = ",\n  ".join(
                "[" + ",".join(render_wit(w) for w in row[2 * s : 2 * (s + ln)]) + "]"
                for row in sub
            )
            parts.append(f"noncomputable def rw{a}_{k}_{t} : List (List Wit) := [\n  {body}]\n")
            names.append(f"({s}, {ln}, rw{a}_{k}_{t})")
        parts.append(
            f"noncomputable def tl{a}_{k} : List (ℕ × ℕ × List (List Wit)) := [{', '.join(names)}]\n"
        )
    for e, k, gs in pieces_of_graphs(graphs):
        body = ",".join(hex(inv_key(*g)) for g in gs)
        parts.append(f"noncomputable def ks{e}_{k} : List ℕ := [{body}]\n")
    ders = derivations(graphs, rows)
    offset = 0
    for e, k, recs in pieces_of_graphs(graphs):
        body = ",\n  ".join(render_der(d) for d in ders[offset : offset + len(recs)])
        parts.append(f"noncomputable def dr{e}_{k} : List Der := [\n  {body}]\n")
        offset += len(recs)
    parts.append("end Formal.Stats.TransformerPebbling.CensusGlueData\n")
    return "\n".join(parts)


def pieces_of_graphs(graphs):
    """The pieces ``(edge count, index, graphs)`` of the sorted census graphs (as ``pieces`` for records)."""
    by_edges = defaultdict(list)
    for g in graphs:
        by_edges[len(g[1])].append(g)
    out = []
    for e in sorted(by_edges):
        for k in range(0, len(by_edges[e]), CHUNK):
            out.append((e, k // CHUNK, by_edges[e][k : k + CHUNK]))
    return out


# ---------------------------------------------------------------------------------------------
# Generated Lean checks (one theorem per piece / unit, chained over modules)
# ---------------------------------------------------------------------------------------------

NS = "Formal.Stats.TransformerPebbling"


def _module(name, prev, doc, opens, body, namespace):
    return (
        f"/-\nGenerated by `python -m scripts.lean_pebble_census` (solved/lean_pebble_census.py). Do not edit by hand.\n{doc}\n-/\n"
        f"import {NS}.{prev}\n\n"
        "set_option Elab.async false\n\n"
        f"namespace {NS}.{namespace}\n\n"
        f"open {opens}\n\n{body}\nend {NS}.{namespace}\n"
    )


def _chain(prefix, first_prev, doc, opens, items, per_module, namespace):
    """Modules ``prefix1, prefix2, ...`` chained by imports, each holding ``per_module`` items (strings)."""
    files, prev = {}, first_prev
    for i in range(0, len(items), per_module):
        name = f"{prefix}{i // per_module + 1}"
        body = "\n".join(items[i : i + per_module])
        files[name] = _module(name, prev, doc, opens, body, namespace)
        prev = name
    return files, prev


def render_checks(graphs=None) -> dict:
    """All generated Lean modules except the two data files: ``{module name: text}``."""
    graphs = census_graphs() if graphs is None else graphs
    layout = row_layout(graphs)
    pcs = pieces_of_graphs(graphs)
    names = [f"bkt{e}_{k}" for e, k, _ in pcs]
    files = {}
    # numeric checks: recOK on every piece
    items = [f"theorem {n}_ok : {n}.all recOK = true := by decide +kernel\n" for n in names]
    f, last = _chain(
        "CensusCheck",
        "Census",
        "Kernel checks of the census records, one evaluation per piece.",
        "CensusData",
        items,
        16,
        "Census",
    )
    files.update(f)
    thms = ", ".join(f"{n}_ok" for n in names)
    agg = (
        "/-- The whole census passes the kernel check. -/\n"
        "theorem census_ok : census.all recOK = true := by\n"
        f"  simp only [census_eq, pieces, List.flatten_cons, List.flatten_nil, List.all_append, {thms},\n"
        "    Bool.and_self, List.append_nil]\n"
    )
    files["CensusChecks"] = _module(
        "CensusChecks", last, "Assembles the piece checks.", "CensusData", agg, "Census"
    )
    # closure units
    items = []
    for (a, k), tiles in layout.items():
        for t, (s, ln) in enumerate(tiles):
            items.append(
                f"theorem ru{a}_{k}_{t} : rowsOK (tile (bsFor {a}) {s} {ln}) bkt{a}_{k} rw{a}_{k}_{t} = true := by\n"
                "  decide +kernel\n"
            )
    f, last = _chain(
        "CensusRowsU",
        "CensusGlue",
        "Kernel checks of the glueing witnesses, one evaluation per unit.",
        "Census CensusData CensusGlueData Complete",
        items,
        25,
        "Complete",
    )
    files.update(f)
    agg = []
    for (a, k), tiles in layout.items():
        alts = " | ".join("rfl" for _ in tiles)
        exs = "\n".join(f"  · exact ru{a}_{k}_{t}" for t in range(len(tiles)))
        agg.append(
            f"theorem rt{a}_{k} : ∀ t ∈ tl{a}_{k}, rowsOK (tile (bsFor {a}) t.1 t.2.1) bkt{a}_{k} t.2.2 = true := by\n"
            f"  intro t ht\n  simp only [tl{a}_{k}, List.mem_cons, List.not_mem_nil, or_false] at ht\n"
            f"  rcases ht with {alts}\n{exs}\n\n"
            f"theorem rtil{a}_{k} : tilesOK 0 (bsFor {a}).length (tl{a}_{k}.map (fun t => (t.1, t.2.1))) = true := by\n"
            "  decide +kernel\n\n"
            f"theorem cov{a}_{k} : ∀ A ∈ bkt{a}_{k}, ∀ B ∈ bsFor {a}, ∃ w1 w2,\n"
            "    witOK true A B w1 = true ∧ witOK false A B w2 = true :=\n"
            f"  cover_tiles rtil{a}_{k} rt{a}_{k}\n"
        )
    per_a = defaultdict(list)
    for a, k in layout:
        per_a[a].append(k)
    for a, ks in per_a.items():
        pieces_a = " ++ ".join(f"bkt{a}_{k}" for k in ks)
        if len(ks) == 1:
            agg.append(
                f"theorem rowcover{a} : ∀ A ∈ bktOf {a}, ∀ B ∈ bsFor {a}, ∃ w1 w2,\n"
                "    witOK true A B w1 = true ∧ witOK false A B w2 = true :=\n"
                f"  fun A hA B hB => cov{a}_{ks[0]} A hA B hB\n"
            )
            continue
        pat = "h"
        for _ in ks[1:]:
            pat = f"({pat}) | h"
        exs = "\n".join(f"  · exact cov{a}_{k} A h B hB" for k in ks)
        agg.append(
            f"theorem rowcover{a} : ∀ A ∈ bktOf {a}, ∀ B ∈ bsFor {a}, ∃ w1 w2,\n"
            "    witOK true A B w1 = true ∧ witOK false A B w2 = true := by\n"
            f"  intro A hA B hB\n  have hA' : A ∈ {pieces_a} := hA\n  simp only [List.mem_append] at hA'\n"
            f"  rcases hA' with {pat}\n{exs}\n"
        )
    cases = "\n".join(f"  · exact rowcover{a}" for a in range(1, MAX_EDGES))
    cases = "\n".join(f"  · exact rowcover{a}" for a in range(1, MAX_EDGES - 1 + 1) if a <= 8)
    agg.append(
        "/-- Every pair of census graphs with at most nine edges in total is covered by a checked witness. -/\n"
        "theorem rows_cover : ∀ a, 1 ≤ a → a ≤ 8 → ∀ A ∈ bktOf a, ∀ B ∈ bsFor a, ∃ w1 w2,\n"
        "    witOK true A B w1 = true ∧ witOK false A B w2 = true := by\n"
        "  intro a h1 h2\n  interval_cases a\n" + cases + "\n"
    )
    files["CensusRows"] = _module(
        "CensusRows",
        last,
        "Assembles the unit checks of the closure table.",
        "Census CensusData CensusGlueData Complete",
        "\n".join(agg),
        "Complete",
    )
    # derivations
    items = [
        f"theorem dp{e}_{k} : dersOK bkt{e}_{k} dr{e}_{k} = true := by decide +kernel\n"
        for e, k, _ in pcs
    ]
    f, last = _chain(
        "CensusDersU",
        "CensusComplete",
        "Kernel checks of the term derivations, one evaluation per piece.",
        "Census CensusData CensusGlueData Complete",
        items,
        16,
        "Complete",
    )
    files.update(f)
    alts = " | ".join("rfl" for _ in pcs)
    exs = "\n".join(f"  · exact dersOK_sound _ _ dp{e}_{k} C hC" for e, k, _ in pcs)
    agg = (
        "/-- Every census graph has a checked derivation. -/\n"
        "theorem ders_cover : ∀ C ∈ census, ∃ d, derOK C d = true := by\n"
        "  intro C hC\n  rw [census_eq, List.mem_flatten] at hC\n  obtain ⟨P, hP, hC⟩ := hC\n"
        "  simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hP\n"
        f"  rcases hP with {alts}\n{exs}\n"
    )
    files["CensusDers"] = _module(
        "CensusDers",
        last,
        "Assembles the derivation checks.",
        "Census CensusData CensusGlueData Complete",
        agg,
        "Complete",
    )
    # isomorphism-invariant keys
    items = []
    for e, k, _ in pcs:
        items.append(
            f"theorem kp{e}_{k} : bkt{e}_{k}.map (fun r => key (tgOf r)) = ks{e}_{k} := by decide +kernel\n"
        )
        items.append(
            f"theorem ke{e}_{k} : bkt{e}_{k}.all (fun r =>\n"
            "    decide (eCnt (tgOf r) = ecount r) && decide r.edges.Nodup) = true := by decide +kernel\n"
        )
    f, last = _chain(
        "CensusKeysU",
        "CensusInv",
        "Kernel checks of the invariant keys, one evaluation per piece.",
        "Census CensusData CensusGlueData Complete",
        items,
        32,
        "Complete",
    )
    files.update(f)
    by_e = defaultdict(list)
    for e, k, _ in pcs:
        by_e[e].append(k)
    agg = []
    for e, ks in by_e.items():
        cat = " ++ ".join(f"ks{e}_{k}" for k in ks)
        kps = ", ".join(f"kp{e}_{k}" for k in ks)
        agg.append(
            f"theorem bk{e} : bkt{e}.map (fun r => key (tgOf r)) = {cat} := by\n"
            f"  simp only [bkt{e}, List.map_append, {kps}]\n\n"
            f"theorem chain{e} : List.IsChain (· < ·) ({cat}) := by decide +kernel\n\n"
            f"theorem keys_nodup{e} : ((bktOf {e}).map (fun r => key (tgOf r))).Nodup := by\n"
            f"  show (bkt{e}.map (fun r => key (tgOf r))).Nodup\n  rw [bk{e}]\n"
            f"  exact (List.isChain_iff_pairwise.1 chain{e}).imp (fun h => h.ne)\n"
        )
    cases = "\n".join(f"  · exact keys_nodup{e}" for e in range(1, MAX_EDGES + 1))
    agg.append(
        "/-- The keys of the graphs of one bucket are pairwise distinct. -/\n"
        "theorem keys_nodup : ∀ a < 9, ((bktOf (a + 1)).map (fun r => key (tgOf r))).Nodup := by\n"
        "  intro a ha\n  interval_cases a\n" + cases + "\n"
    )
    alts = " | ".join("rfl" for _ in pcs)
    exs = "\n".join(
        f"  · have h := List.all_eq_true.1 ke{e}_{k} r hr\n    simpa using h" for e, k, _ in pcs
    )
    agg.append(
        "/-- The edge count is recovered by `eCnt` and edge lists have no repetitions. -/\n"
        "theorem census_props : ∀ r ∈ census, eCnt (tgOf r) = ecount r ∧ r.edges.Nodup := by\n"
        "  intro r hr\n  rw [census_eq, List.mem_flatten] at hr\n  obtain ⟨P, hP, hr⟩ := hr\n"
        "  simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hP\n"
        f"  rcases hP with {alts}\n{exs}\n"
    )
    files["CensusKeys"] = _module(
        "CensusKeys",
        last,
        "Assembles the key checks.",
        "Census CensusData CensusGlueData Complete",
        "\n".join(agg),
        "Complete",
    )
    return files


def render_all() -> dict:
    """Every generated file: ``{path relative to the TransformerPebbling directory: text}``."""
    graphs = census_graphs()
    records = census(graphs)
    out = {"CensusData.lean": render(records), "CensusGlueData.lean": render_glue(graphs)}
    for name, text in render_checks(graphs).items():
        out[f"{name}.lean"] = text
    return out
