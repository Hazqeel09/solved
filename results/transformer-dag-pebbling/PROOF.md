# Series decomposition of black pebbling, and the pebbling number of stacked transformer DAGs

**Status: proof draft; independent mathematical review pending; Lemmas A and A′, Results 1-4 and the series-parallel census of Result 5 formalized in Lean 4 / Mathlib (see [FORMALIZATION.md](FORMALIZATION.md)).**
Results 1-4 are written proofs by the author (an AI assistant, see Disclosure); each was
re-derived in this write-up and the finite instances were checked by brute force. Result 5 is a finite
computation only. The proofs have not been reviewed by an independent person.

## Setting

Conventions follow the sibling entry `dag-visit-bound-gap`. A DAG `G` has an edge `u>v` when `u`
is an immediate predecessor of `v`. A *configuration* is a set of pebbled vertices. A *run* is a
sequence of configurations `C_0 = ∅, C_1, …` in which each `C_{t+1}` arises from `C_t` by one move:
place a pebble on a vertex `v ∉ C_t` all of whose predecessors are in `C_t` (a source can always
be pebbled), remove a pebble, or (**sliding**) move the pebble of a predecessor `u` of `v` onto `v`
(allowed when all predecessors of `v` are in `C_t`). **Recomputation is allowed**: a vertex may be
pebbled many times. The *peak* of a run is `max_t |C_t|`.

All DAGs here are *single-sink*: one sink and every vertex is an ancestor of it. For such a `G`,
`p_s(G)` (sliding) and `p(G)` (no sliding) are the least peaks of runs that put a pebble on the
sink. This equals the "every vertex pebbled at least once" number of `dag-visit-bound-gap`,
because placing a vertex needs all its predecessors pebbled at that moment, so a pebble on the
sink forces a pebble on every ancestor earlier.

*Pinned pebbling.* If `m` is a source of `G`, `p_pin(G; m)` (and `p_s,pin`) is the least peak
over runs that start from the configuration `{m}`, never remove `m` and never slide it, and put a
pebble on the sink. The pinned pebble counts.

*Restriction.* A vertex set `W` is *predecessor-closed* if the predecessors of members of `W`
lie in `W`.

*One-shot (no recomputation) cost.* A one-shot schedule is a topological order of the vertices,
with non-negative integer weights `w`. After computing a set `D`, the live vertices are those in
`D` that are the sink or have a successor outside `D`. Computing `v` at live weight `L` costs
`L + w(v)` (no sliding), or `max(L, L - f + w(v))` with sliding, where `f` is the weight of the
predecessors of `v` whose successors are all in `D ∪ {v}` and that are not the sink. The cost of
an order is the maximum step cost, and `π(G; w)` (`π_s`) is the minimum over orders. With unit
weights these are `π(G)` and `π_s(G)`. This is the model of the sibling entry `one-shot-registers` for
two-operand rules; it is also the model of the usual exact dynamic program over computed sets for no-recompute scheduling. `π(G; w; pin m)` is the same with `m` (a source)
computed first.

*Cut vertex.* A vertex `m` that is not the sink is a *cut vertex* of `G` if (i) every vertex is
an ancestor of `m`, equal to `m`, or a descendant of `m`, and (ii) no ancestor of `m` has a
successor that is a descendant of `m`. Put `V1 = {m} ∪ anc(m)` and `V2 = {m} ∪ desc(m)`, `G1 = G[V1]`
(sink `m`) and `G2 = G[V2]` (unique source `m`, sink the sink of `G`). Then `V = V1 ∪ V2`,
`V1 ∩ V2 = {m}`, `V1` is predecessor-closed, every vertex of `V2 \ {m}` has all its predecessors in
`V2`, and the edge set of `G` is the union of those of `G1` and `G2` (an edge into `V2 \ {m}` starts
in `V2` by (ii); an edge into `V1` starts in `V1`).

*Stacked transformer DAG* `T(L, H)` for `L, H ≥ 1`. Vertex `x_0` is the input. Block `b = 1..L`
reads `x = x_{b-1}` and has vertices `h = LN(x)`; for each head `j = 1..H` the vertices `q_j, k_j, v_j`
(each reads `h`) and `a_j` (reads `q_j, k_j, v_j`); `o` (reads all `a_j`); `y = x + o`
(reads `x, o`); the path `h2` (reads `y`) `> u > g > d`; and `x_b` (reads `y, d`). The sink is `x_L`.
So `|T(L,H)| = 1 + L(4H + 8)`. Variants: `norm = False` deletes `h, h2` (their readers read `x`, `y`);
`mlp = False` deletes `h2, u, g, d` and sets `x_b = y`.
*Residual chain* `R(L, m)`: `x_{i+1} = x_i + f_i` where `f_i` is a path of `m ≥ 1` vertices starting at a child of `x_i`.

## Results

1. **(Series sandwich; elementary, likely folklore; proved.)** If `m` is a cut vertex of `G`,
   then in both conventions
   `max(p(G1), p(G2)) ≤ p(G) ≤ max(p(G1), p_pin(G2; m))`, where `G2` is read with `m` as an
   ordinary source; the same holds for `p_s`. Both inequalities can be strict.
2. **(One-shot decomposition; proved.)** For a cut vertex `m` and any non-negative integer weights,
   in both conventions
   `π(G; w) = max( π(G1; w|V1), π(G2; w|V2; pin m) )`.
   So a one-shot optimum is exactly the maximum over the blocks between consecutive cut
   vertices, each solved with its input pinned.
3. **(Proved.)** `π ≥ p` and `π_s ≥ p_s` for every single-sink DAG. For residual chains `R(L, m)`,
   `L, m ≥ 1`: `p_s = 2`, `p = 3`, `π_s = 2`, `π = 3`.
4. **(Stacked transformers; proved for the DAG `T(L, H)` above, all `L, H ≥ 1`, unit weights.)**
   `p_s(T(L,H)) = H + 2` if `L = 1` and `H + 3` if `L ≥ 2`; `p(T(L,H)) = p_s(T(L,H)) + 1`.
   `π_s(T(L,H)) = H + 3` and `π(T(L,H)) = H + 4` for every `L ≥ 1`. In particular, for `L = 1` the
   one-shot optimum exceeds the recompute number by one, and for `L ≥ 2` they agree.
5. **(Finite verification.)** Brute-force values for `T(L, H)` and variants, residual chains, and a
   census of the two-terminal series-parallel DAGs of at most nine edges (1,397 isomorphism
   classes; *two-terminal series-parallel DAG* means a DAG built from single edges by series and parallel
   composition, i.e. given by a term with at most nine edge leaves, see Verification): recomputation beats every one-shot order on 278 of them, first at five vertices, for
   example the DAG with edges `0>1 1>2 1>3 2>3 0>4 3>4`, where `p_s = 2` and `π_s = 3`.

6. **(Observation, derived from a published theorem; not a new theorem.)** Unit-weight recompute pebbling of single-sink DAGs of treewidth at most two
   (so series-parallel) and bounded in-degree is decidable in quasi-polynomial time, via the `O(k log n)` pebble bound of Kumar et al.
7. **(Sketch plus exhaustive check; not a theorem.)** A block-chain dynamic program for weighted forward + backward rematerialisation is exact over persistent
   schedules with contiguous backward episodes and strictly above the all-schedule optimum on three explicit instances (four mechanisms).

## Proofs

**Lemma A (restriction).** Let `C_0, …, C_T` be a run of `G` and `W` a predecessor-closed set.
Then `C_t ∩ W` is a run of `G[W]` after deleting repeated configurations, with
`|C_t ∩ W| ≤ |C_t|`. *Proof.* Removal of `w ∈ W` is a removal; removal outside `W` changes nothing.
Placing `w ∈ W`: its predecessors lie in `W` and in `C_t`, hence in `C_t ∩ W`. A slide `u→v` with `v ∈ W` has
`u ∈ W` and restricts to a slide; with `v ∉ W` it restricts to a removal of `u` or to nothing. ∎

**Lemma A′ (restriction to `V2`).** For a cut vertex `m`, `C_t ∩ V2` is a run of `G2` (with `m`
a source). Same proof, with two additions: a placement of `m` (or a slide onto `m` from outside `V2`) restricts to
a placement of `m`, legal in `G2`; and every successor of a vertex of `V2` lies in `V2`, so no slide leaves `V2`.
Sizes: `|C_t ∩ V2| ≤ |C_t|`. ∎

**Proof of Result 1.** Lower bounds. A run of `G` that pebbles the sink pebbles every ancestor, in
particular `m`. By Lemma A with `W = V1`, truncated at the first time `m` is pebbled, the restriction is a run of `G1` with peak at
most that of the run: `p(G) ≥ p(G1)`. By Lemma A′ the restriction to `V2` is a run of `G2`
reaching the sink: `p(G) ≥ p(G2)`. Upper bound. Run `G1` with peak `p(G1)` until `m` is pebbled,
remove every other pebble (sizes only go down), then follow a pinned run of `G2` from `{m}`; its
legal moves are legal in `G` because the predecessors of `V2 \ {m}` lie in `V2`. The peak is at most the maximum.
Strictness: see Result 4 and the computed examples below (`T(1,1)` cut at `x_0`: `p_s = 3 < p_s,pin = 4`; `T(2,1)` cut at `x_1`: `max(3,3) = 3 < 4`). ∎

**Proof of Result 2.** Every ancestor of `m` precedes `m` and every vertex of `V2 \ {m}` is a descendant
and follows `m`, so each order is `σ1 σ2` with `σ1` an order of `V1` ending in `m` and `σ2` an order of
`V2` beginning with `m`, and every such pair arises. During `σ1`, for `u ∈ V1 \ {m}` all
successors are in `V1` (by (ii) and `V = V1 ∪ V2`), and `m` has successors outside `D`, so it is live, exactly as the
sink `m` of `G1`; hence live sets, freed weights and step costs equal those of `G1`. During `σ2` (computed set `D = V1 ∪ D2`),
vertices of `V1 \ {m}` are dead (successors all in `V1 ⊆ D`, and none is the sink), `m` is live iff it
has a successor outside `D`, as in `G2`, and the other vertices and their predecessors lie in `V2`;
so costs equal those of `G2` with `m` computed first, except that `G2` charges the first step
`w(m)`, which is at most the cost of computing `m` in `G1`. Therefore the cost of `σ1 σ2` is
`max(cost1(σ1), cost2(σ2))`, the two parts are chosen independently, and the minimum is the maximum of the minima. ∎

**Proof of Result 3.** *`π ≥ p`.* Convert an order into a run: compute `v` by sliding from a
predecessor that dies (sliding case) or by placing, then remove every dead vertex. The pebble count
before each placement is the live weight `L`, after it `L + 1` or `L` (slide), as in the cost.
So the peak of the run is at most the cost (unit weights). *Residual chain, upper bound.* With `x = x_i` pebbled,
place the first vertex of `f_i`, slide along the path (2 pebbles), slide the last path vertex onto `x_{i+1}`
(its predecessors `x_i` and the last path vertex are pebbled), remove `x_i`. Peak 2; it is one-shot, so `π_s ≤ 2`.
Without sliding, place and remove: peak 3, `π ≤ 3`. *Lower bound.* `x_1` has two distinct predecessors
that are both pebbled just before it is pebbled, so `p_s ≥ 2`, and without sliding `p ≥ 3`. Then `π ≥ p`. ∎

**Proof of Result 4 (upper bounds).** Replayed schedules are produced by
`solved.dag_pebbling.transformer_schedule` and replayed by `replay_schedule` for `H = 1..4` and
`L ∈ {1,2,3,6}` in the tests. The counts are as follows. *`L = 1`:* for each head `j`, place `x_0`, slide
it onto `h`, place `q_j, k_j`, slide `h` onto `v_j`, slide `q_j` onto `a_j`, remove `k_j, v_j`; the live
set is `{a_<j}` plus at most three vertices, peak `(j-1) + 3 ≤ H + 2`. Then place `x_0` again (`H + 1`
pebbles), slide `a_H` onto `o`, remove `a_1..a_{H-1}`, slide `o` onto `y`, remove `x_0`; for the second
half place `h2` (with `y` held), slide along `u, g, d`, slide `d` onto `x_1`, remove `y`: at most 2 pebbles.
Peak `H + 2`.
*`L ≥ 2`:* keep `x = x_{b-1}` pebbled throughout block `b`. For head `j` place `h` (not slide: `x` is
needed), `q_j`, `k_j`, slide `h` onto `v_j`, slide `q_j` onto `a_j`, remove `k_j, v_j`; the live set is
`{x} ∪ {a_<j}` plus three, peak `1 + (j-1) + 3 ≤ H + 3`. Then slide `a_H` onto `o`, remove the other
`a`, slide `o` onto `y`, remove `x`, and run the second half as above. Without sliding every slide
becomes a placement then a removal, adding at most one to the peak: `p ≤ p_s + 1`. One-shot upper
bound `π_s ≤ H + 3`: per block compute `h`, then `q_j, k_j, v_j, a_j` for `j < H` keeping `x, h` live
(live weight before `v_j` is `2 + (j-1) + 2`, peak `j + 4 ≤ H + 3`), then the last head with `h` dying into `v_H`
(live before: `x`, the `H - 1` earlier `a`, `q_H, k_H, h`: peak `H + 3`), and so on; every block ends with only
`x_b` live. For `π` add one.

**Proof of Result 4 (lower bounds).** Fix a run of `G = T(L, H)` that pebbles the sink and a block `b`
whose `y_b` is pebbled at some move `T` (the move that puts a pebble on `y_b`; so `x_{b-1}, o_b ∈ C_{T-1}`).
Index moves by the configuration they produce: move `t` turns `C_{t-1}` into `C_t`.

*Head lemma.* There are indices `V < U < T` and a head `j*` of block `b` such that (a) `C_{V-1}`
contains the `H + 2` distinct vertices `S = {q_{j*}, k_{j*}, v_{j*}} ∪ {a_j : j ≠ j*}` of block `b`, (b) move `V` puts a pebble
on `a_{j*}`, and (c) for every `t` with `V ≤ t ≤ T-1`, `C_t` contains `a_{j*}` or `o_b`.
*Proof.* Let `U ≤ T-1` be the last move that puts a pebble on `o_b`. Since `o_b ∈ C_{T-1}`,
`o_b` stays pebbled on `[U, T-1]`. At `U` all `a_j ∈ C_{U-1}`. For each `j`, let `V_j ≤ U-1` be the last move putting a
pebble on `a_j`; `a_j` stays on `[V_j, U-1]`. The `V_j` are distinct (one pebble per move); let `V = V_{j*}` be the largest. For `j ≠ j*`,
`V_j ≤ V - 1 ≤ U - 1`, so `a_j ∈ C_{V-1}`; and the predecessors `q,k,v` of `a_{j*}` are in `C_{V-1}` (they are required for move `V`).
(c): `a_{j*}` covers `[V, U-1]`, and `o_b` covers `[U, T-1]`. ∎

*Consequences.* Move `V` is a placement or a slide, so `|C_{V-1}| ≥ H + 2`, hence every run has
peak `≥ H + 2`; without sliding `|C_V| ≥ H + 3`. This proves `p_s(T(1,H)) ≥ H + 2` and `p(T(1,H)) ≥ H + 3`
(`b = 1`; the sink forces `y_1` to be pebbled). It also gives `p_s(G') ≥ H + 2` and `p(G') ≥ H + 3` for
every `G' = T(L', H)` with `L' ≥ 1`.

*Case `L ≥ 2`, sliding.* Take `b = 2`, and suppose the peak is `k = H + 2` (smaller `k` is impossible by the
consequence). Then `C_{V-1} = S` exactly, and `C_V` has `H + 2` elements, so it is `S` with one of
`q,k,v` replaced by `a_{j*}` (the move is a slide). None of these vertices lies in `A = anc(x_1) ∪ {x_1}`
(they belong to block 2 and are not ancestors of `x_1`), so `C_V ∩ A = ∅`. Since `x_1 ∈ C_{T-1}`, let `W ∈ (V, T-1]`
be the last move that puts a pebble on `x_1`. `A` is predecessor-closed and `G[A] ≅ T(1, H)`. By Lemma A, `(C_t ∩ A)_{t=V..W}` is
a run of `G[A]` from the empty configuration that pebbles its sink `x_1`. By (c), for every `t ∈ [V, W]` the configuration `C_t` also
contains `a_{j*}` or `o_b`, which are not in `A`, so `|C_t ∩ A| ≤ k - 1 = H + 1`. This contradicts `p_s(T(1,H)) ≥ H + 2`.
Hence `p_s(T(L,H)) ≥ H + 3` for `L ≥ 2`.

*Case `L ≥ 2`, no sliding.* Suppose `k = H + 3`. Then `C_V = S ∪ {a_{j*}}` has `H + 3` elements, so `C_V ∩ A = ∅` as before, and the
same restriction gives a run of `T(1,H)` with peak `≤ H + 2`, contradicting `p(T(1,H)) ≥ H + 3`. So `p ≥ H + 4`.

Together with the upper bounds, `p_s = H + 2` (`L = 1`), `H + 3` (`L ≥ 2`), `p = p_s + 1`.

*One-shot lower bound.* In a one-shot order of `T(L, H)`, consider the block `b = 1` and the last of the `a_j` to be
computed, say `a_{j*}`. At that step the other `H - 1` heads' `a_j` are live (their only successor `o` is not computed), the vertices `q,k,v` of `j*`
are live (their successor `a_{j*}` is the step), and `x_0` is live (its successor `y_1` comes after `o`). These are `H + 3` distinct vertices, so
the cost of that step is at least `H + 3` (with or without sliding), and `π_s ≥ H + 3`, `π ≥ H + 4` (the new vertex adds one). Combined with the
upper bound, `π_s = H + 3`, `π = H + 4` for all `L`. ∎

**Result 4 versus Result 1.** `T(1,1)` cut at its source `x_0`: `G1` is a single vertex, `p_s(G) = 3`,
but `p_s,pin(G; x_0) = 4`: by the head lemma some configuration holds the `H + 2 = 3` vertices of `S`, none of which is `x_0`, and the pinned `x_0` is one more (and a pinned schedule with 4 exists by the same schedule with `h` placed instead of slid). So the upper bound of Result 1 is strict.
`T(2,1)` cut at `x_1`: `G1` and `G2` are copies of `T(1,1)` with `p_s = 3`, but `p_s(T(2,1)) = 4`, so the lower bound is strict.
The computations are in the tests.

**Result 5.** Computational; see Verification. No proof is claimed for any `n` beyond the enumerated range. The census values and the completeness of the list (for terms with at most nine edges) are kernel-checked in Lean; see [FORMALIZATION.md](FORMALIZATION.md).

## Verification

Code: `solved/dag_pebbling.py` (extended; the original exhaustive search over (pebbled, ever-pebbled)
pairs is kept and capped at ten vertices): `single_sink`, `sink_pebbling_number` (depth-first search over pebble sets of at most `k` vertices; pinned variant),
`one_shot_peak` (Dijkstra over computed sets; weights; pinned), the generators `transformer_dag`,
`residual_chain_dag`, `series_parallel_dags` (terms of edge series/parallel compositions, deduplicated by an exact
isomorphism test), the explicit schedule `transformer_schedule`, and `replay_schedule` (uncapped by argument).

Tests (`tests/test_transformer_dag_pebbling.py`, under ten seconds on an idle machine): the new search agrees with the old one and with an
independently written frozenset search on 60 random single-sink DAGs with at most seven vertices in both conventions; `one_shot_peak` agrees with
an exhaustive enumeration of orders with random weights, both conventions; `π ≥ p` on random DAGs up to nine vertices; the sandwich of Result 1 and the equality of Result 2
(random weights, both conventions) on 60 random glued pairs; Result 4's values for `(H, L) ∈ {(1,1),(1,2),(1,3),(2,1)}` (all four numbers), the variants, and the stored certificate; replayed schedules
up to `H = 4`, `L = 6` (145 vertices); both strictness examples; the five-vertex series-parallel example against two independent oracles; and the
stored certificate. Edge cases: single vertex, path, `H = 1`, `L = 1`, the no-sliding variant, zero weights, invalid pins and weights, invalid generator arguments.

Certificate: `checks/transformer_dag_pebbling.py`, expected output `checks/expected/transformer-dag-pebbling.json`.

### Transformer DAGs `T(L, H)` (exact; `p_s`, `p` recompute with and without sliding; one-shot likewise)

| H | L | n | p_s | p | one-shot (slide) | one-shot (no slide) |
|---|---|---|---|---|---|---|
| 1 | 1 | 13 | 3 | 4 | 4 | 5 |
| 1 | 2 | 25 | 4 | 5 | 4 | 5 |
| 1 | 3 | 37 | 4 | 5 | 4 | 5 |
| 2 | 1 | 17 | 4 | 5 | 5 | 6 |
| 2 | 2 | 33 | 5 | 6 | 5 | 6 |
| 3 | 1 | 21 | 5 | 6 | 6 | 7 |
| 3 | 2 | 41 | 6 | 7 | 6 | 7 |
| 4 | 1 | 25 | 6 | 7 | 7 | 8 |

(The row `(H, L) = (1,3)` is checked by the tests; the other rows are in the stored certificate. An earlier, separately written search by the author reported the same pattern for `(1,4)`, `(2,3)` and `(2,4)`: `p_s = 4, 5, 5`; that run is not stored here.)
Variants without `h, h2` or without the second half (`H = 1`, `L = 1, 2`; also both removed with `H = 1, 2, 3`, small `L`) give the same `H + 2` / `H + 3` pattern.
Residual chains `R(L, m)`, `L = 1..4`, `m = 1..3`: always `p_s = 2`, `p = 3`, one-shot `2` and `3`.

### Series-parallel census (two-terminal SP DAGs given by terms with at most nine edges)

*Definition used throughout.* A two-terminal series-parallel DAG is the graph of a *term*: a single edge `u>v`, or the
series composition of two terms (the sink of the first is identified with the source of the second) or their parallel
composition (sources identified, sinks identified; a repeated edge collapses to one). The census lists, up to
terminal-preserving isomorphism, the graphs of all terms with at most nine edge leaves
(`solved.dag_pebbling.series_parallel_dags`); this is the definition that the census, the table below and the Lean
statements use. Lean (`Complete.census_complete`, `census_realizable`, `census_distinct`) proves: every realization of such a
term is isomorphic to a listed graph, every listed graph is a realization of a term with as many leaves as edges, and
no two listed graphs are isomorphic. That every *simple* two-terminal series-parallel DAG with at most nine edges
arises from a term with at most nine leaves is not proved (it is plausible, since a duplicate-free decomposition
exists, but it was not checked here); the `n ≤ 6` completeness remark below relies on it and on the quoted edge bound.

Complete for `n ≤ 6` vertices (a simple two-terminal series-parallel graph on `n` vertices has at most `2n - 3` edges, which is
at most nine for `n ≤ 6`; this edge bound is quoted, not re-derived); partial for `n ≥ 7`.

| n | classes | recompute < one-shot (sliding) | same without sliding |
|---|---|---|---|
| 2 | 1 | 0 | 0 |
| 3 | 2 | 0 | 0 |
| 4 | 8 | 0 | 0 |
| 5 | 38 | 2 | 2 |
| 6 | 208 | 25 | 25 |
| 7 | 626 | 133 | 133 |
| 8 | 450 | 118 | 118 |
| 9 | 63 | 0 | 0 |
| 10 | 1 | 0 | 0 |
| total | 1397 | 278 | 278 |

In no class does the one-shot value fall below the recompute value (checked by the script, as Result 3 requires).
The five-vertex example `0>1 1>2 1>3 2>3 0>4 3>4` has the replayed two-pebble schedule
`place 0, slide 0>1, place 2, slide 1>3, remove 2, place 0, slide 0>4`: the source `0` is re-pebbled to build `4`, and every order without recomputation needs three.


## Exploratory results (sketch and evidence only; not theorems)

**Observation 6 (quasi-polynomial bound for treewidth at most two; derived, short).** Let `G` be a
single-sink DAG on `n` vertices with maximum in-degree `d` whose underlying undirected graph has treewidth at most `k`
(two-terminal series-parallel DAGs have `k = 2`). Kumar, Purohit, Svitkina, Vee and Wang (NeurIPS 2019, Theorem 5 and Corollary 6) construct,
in time polynomial in `n` for fixed `k`, a schedule that computes the sink with peak memory `O((M_in + k M_max) log n)`, where `M_in` is the largest
total size of the inputs of one node and `M_max` the largest tensor, with recomputation allowed. *The bound covers the game of this entry:* sizes are
one, so `M_in = d` and `M_max = 1`; the schedule may compute a node many times; their memory at step `i` counts the node being computed, its inputs and the
tensors needed later, which is the pebble count of the no-sliding game (so it bounds `p`, hence also `p_s ≤ p`); and the goal is that the final node is
computed, with every node an ancestor of it, as here. Hence `p_s(G) ≤ p(G) ≤ c (d + k) log n` for a constant `c`. A decision procedure for "is `p ≤ B`?"
answers yes when `B ≥ c (d + k) log n`, and otherwise searches the at most `n^B` configurations of at most `B` pebbles, in time `n^{O((d + k) log n)}`.
So for bounded `d` (or `d = polylog n`) the unit-weight recompute pebbling number of series-parallel DAGs is decidable in quasi-polynomial time, and a
polynomial-time many-one reduction proving it PSPACE-hard (NP-hard) on such DAGs would put PSPACE (NP) inside quasi-polynomial time.
Caveats: the dependence on `d` is real (a vertex with `d` predecessors needs `d` pebbles); the argument uses only the quoted theorem and was not
checked against the proof; it does not give a polynomial algorithm and does not apply to weighted instances; the known PSPACE-completeness reduction
(Gilbert, Lengauer and Tarjan) was not inspected, so no statement is made about which graph classes it uses.

**Observation 7 (block chains with a backward pass; sketch and exhaustive check).** Take a chain of blocks (cut vertices as in Result 1), weights, scratch space
and, for each block, the backward graph obtained by reverse-mode differentiation (the backward node of a tensor reads the gradients of its consumers and the tensors they save;
parameter gradients are emitted and freed at once; the input and the seed gradient are sources; everything else may be recomputed). Solve each block's local problem
exactly as a (peak, time) Pareto frontier and combine blocks by the dynamic program of Beaumont et al. (arXiv 1911.13214) over states `(l, r, memory, keep)`,
with the choice at each step between checkpointing a block input and storing a subset of one block's forward tensors. *Sketch:* every value of this program is realised by a legal
schedule of the stated peak (induction on the recursion), and it equals the optimum over *persistent* schedules (a stored value is kept until the backward that uses it)
with *contiguous* backward episodes (induction on the first retained value, as in the cited paper). *Evidence:* an independent exhaustive search over all schedules
(`solved/adjoint_chain.py` holds the search) compared with the program: it was never below the exhaustive optimum on about 2,500 (instance, memory) points
of random instances with at most 22 nodes; it equalled the exhaustive optimum on 1,162 of 1,299 points of one two-block family and the optimum over contiguous-episode schedules on 1,290 of them.
These runs are from the author's research code; they are not stored in this repository. *Not claimed:* optimality over all schedules, a written proof, any polynomial bound
independent of the memory parameter (the program is pseudo-polynomial in the memory and exponential only in block size).

*Four mechanisms by which the program is strictly above the all-schedules optimum.* Three explicit instances are in `solved/adjoint_chain.py` (`BREAKERS`), each with the optimum over all
schedules at a given memory cap, reproduced exactly by the search in the tests. The values of the block-chain program on them (infeasible, 41, infeasible) come from the author's implementation, which is not in this repository.

| Name | Mechanism | Cap | All-schedule optimum | Block-chain program |
|---|---|---|---|---|
| `cross_block_regeneration` | a block input is dropped, then recomputed just in time inside a later backward episode; the by-products are reused (a variant that allows the recomputation but not the reuse gives 47) | 15 | 42 | infeasible |
| `regeneration_from_stored_set` | a block input is regenerated from the previous block's partially stored internals instead of being kept | 17 | 39 | 41 |
| `non_persistent_checkpoint` | on a chain of single-op blocks a checkpoint is dropped and recomputed later | 10 | 42 | infeasible |

(The first row shows two of the four named mechanisms, cross-block regeneration and by-product reuse; the third and fourth rows are regeneration from a stored set and non-persistence. The research saw the second kind on further instances that are not recorded here.)
Whether any simple condition excludes these cases is open; "the backward of a block needs its input only at the start" was suggested and not proved.

*Evidence only: a GPT-2-small-like stack.* Model: 12 blocks of four coarse operations, tensor weights in units of one hidden-state tensor, backward cost twice forward, no fused attention.
The author's implementation of the program above gave a minimum peak of 41 units for 2, 4, 8, 12 and 24 layers (independent of depth), against 272 for storing everything with 12 layers,
and extra time over storing everything of 5% at 78 units (a two-mode store-input-or-store-all variant needed 172). These are outputs of the same unstored code under a hand-chosen cost model, no real memory was measured, and they are not claims about any framework.

## Open problems

1. *Polynomial algorithm.* Is there a polynomial-time algorithm for the pebbling number with recomputation (unit weights) of two-terminal series-parallel DAGs? (Observation 6 gives quasi-polynomial time for bounded in-degree, so NP- or PSPACE-hardness there is unlikely.)
   The one-shot version is NP-hard in the weighted case and FPT in the maximum out-degree (Jin et al.); Result 5 shows that the one-shot value is
   not the recompute value even for series-parallel DAGs. Is the unit-weight recompute problem on SP DAGs NP-hard? No algorithm or hardness proof was found.
2. *Weighted Result 4.* For vertex weights on `T(L,H)` (peak total weight), what is the recompute pebbling number? The cut argument of the
   lower bound adapts in outline (counts replaced by weights, `H + 2` by the weighted number of one block), but it was not worked out or tested.
3. *Adjoint graphs.* Add the backward chain `b_i` reading `b_{i+1}` and `x_i`/`f_i`. Brute force (not in the certificate) gave, for the residual chain adjoint, `p_s = 2, 2, 3, 3, 3, …` for
   `L = 1, 2, 3, …` up to `L = 14`, with one-shot values growing as `2, 3, 4, 5, 6` for `L = 1..5`, and for the coarse one-head transformer adjoint `p_s = 4, 5, 5, 5` for `L = 1..4`. Whether `p_s = 3` for all
   `L ≥ 3` (residual) and `5` for all `L ≥ 2` (transformer) is open; the schedules achieving them take `Θ(L²)` steps, so the space-only number is not a useful design target there.
4. *Time.* This entry minimises space only; recomputation time is unbounded in `p`. A statement with a bound on the number of recomputations is not addressed.
5. *Strictness of the series sandwich.* A characterisation of when `p(G) = max(p(G1), p(G2))` is not given.

## Novelty and prior work

Novelty: **mixed**.

* *Known:* black pebbling is PSPACE-complete (Gilbert, Lengauer and Tarjan, SIAM J. Comput. 9, 1980; after
  Lingas 1978, not read); one-shot pebbling and register allocation are NP-complete (Sethi, SIAM J. Comput. 4, 1975);
  tree pebbling numbers (Ershov 1958; Sethi and Ullman 1970; Lengauer and Tarjan, IPL 1980; entry `tape-dag-pebble-memory-barriers`);
  weighted one-shot pebbling is strongly NP-complete on out-trees and pumpkins, with an FPT algorithm for series-parallel graphs, and uses
  optimal "dominant" schedules of subgraphs (Jin, Purohit, Svitkina, Vee and Wang, arXiv 2312.13526, abstract only). Result 2 is a series-composition
  statement of the same kind and is probably contained in or easily derived from that paper's tools; **it was not checked against its full text**, and no priority is claimed.
  Rematerialisation work (Chen et al. 2016, Kusumoto et al. 2019, Jain et al. 2020 "Checkmate", Beaumont et al. 2020 for chains) solves
  scheduling with recomputation heuristically or exactly for chains and by integer programming in general; none was read for a decomposition statement.
* *Known framework, new instantiation (sketch only):* Observation 7 lifts the dynamic program of Beaumont, Eyraud-Dubois, Herrmann, Joly and Shilova (arXiv 1911.13214; the abstract was fetched) from atomic stages to block gadgets and records its failure cases; that paper itself notes that non-persistent schedules can win. Observation 6 uses Kumar, Purohit, Svitkina, Vee and Wang, *Efficient Rematerialization for Deep Networks* (NeurIPS 2019; the text was read for Theorem 5, Corollary 6 and the memory model).
* *Elementary and probably folklore, no source found:* Result 1 (series sandwich with a pinned input) and Result 3.
* *No earlier statement found; the search may be incomplete:* the exact pebbling number of stacked transformer DAGs (Result 4), including the
  `L = 1` versus `L ≥ 2` difference and the fact that the one-shot optimum overstates the `L = 1` value; the census of Result 5. Result 4 is a statement about
  one specific graph family under unit weights and is easy once the cut argument is seen; it is not a statement about real memory use.

Dated search record (2026-12-06): arXiv full-text and listing searches on pebbling with recomputation, series-parallel, transformer and
checkpointing; the abstract of arXiv 2312.13526 was fetched and read (the title and authors above are from it); the title of arXiv 1604.05510
("Pebbling Meets Coloring: Reversible Pebble Game On Trees", Komarath, Sarma and Sawlani; polynomial time for the reversible game on trees) was
fetched. The text of Kumar et al. (NeurIPS 2019) was read for Observation 6; the abstract of Beaumont et al. (arXiv 1911.13214) was fetched. Titles and venues of Lingas, Gilbert-Lengauer-Tarjan (*The pebbling problem is complete in polynomial space*, as cited by Kumar et al.), Sethi, Chen et al., Jain et al., Beaumont et al. and Rockmate (arXiv 2307.01236) are
from search results or memory and were not opened. Absence from a handful of searches is not proof of absence.

## Scope and limitations

* Unit weights for the recompute results; weighted statements are proved only for the one-shot model (Result 2).
* `T(L,H)` is the forward pass with the exact vertex set above; attention internals are one vertex per head. Other granularities (a single vertex for the
  whole attention) give other numbers.
* The pebble game measures space only, with sources free to recompute. If the input `x_0` may not be recomputed, `p_s(T(1,H))` is `H + 3`, equal to the one-shot value; for `L ≥ 2` the
  value `H + 3` is unchanged (the lower bound is the same and the upper schedule never re-places `x_0`). This variant is not separately verified by brute force.
* Results 4 and 5 for `n` above the tested range rest on the proofs (Result 4) or are unknown (Result 5).
* Lean 4 / Mathlib formalization covers Lemmas A and A′, Results 1-4, the strictness examples of Result 1 (including `p_s(G2) = 3` for `T(2,1)`) and the series-parallel census of Result 5: kernel-checked exact values of `p`, `p_s`, `π`, `π_s` for all 1397 listed graphs, and completeness of the list for series-parallel terms with at most nine edges, realizability of every listed graph by such a term, and pairwise non-isomorphism of the listed graphs (the statement about simple graphs with at most nine edges and the brute-force tables for `T(L, H)` are not formalized). Results 6-7 and the variants above are not formalized. See [FORMALIZATION.md](FORMALIZATION.md).

## Disclosure

Drafted with AI assistance (Claude). The proofs and the code were written by the assistant; the finite
checks were run by it. No independent human or tool review of the proofs has taken place.
