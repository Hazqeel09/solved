# Exact series reduction for black pebbling with recomputation, and series-parallel DAGs

**Status: proof draft; independent mathematical review pending; Theorem 1 (series reduction) and its corollaries
formalized in Lean 4 / Mathlib (see [FORMALIZATION.md](FORMALIZATION.md)). The motivating open problem (is the unit-weight
recompute pebbling number of two-terminal series-parallel DAGs polynomial-time computable?) is NOT resolved here.**
Theorems 1 and 2 are written proofs by the author (an AI assistant, see Disclosure), re-derived in the Lean development and
checked by brute force on every series-parallel DAG with at most eight vertices (and by sampling beyond). The negative results and
the census extension in the last sections are finite computations only.

## Question

Sibling entry: [`transformer-dag-pebbling`](../transformer-dag-pebbling/PROOF.md) (game, notation, Result 1 and Open problem 1).
*Is the unit-weight black pebbling number **with recomputation** of two-terminal series-parallel DAGs computable in polynomial
time, or is it NP-hard (PSPACE-hard)?* Known context: one-shot weighted pebbling is strongly NP-complete on out-trees and pumpkins and
FPT in the out-degree on series-parallel graphs; the general game is PSPACE-complete; trees are easy. For series-parallel DAGs the
recompute number differs from the one-shot number (sibling Result 5, extended below).

## Setting

The game is that of the sibling entry, in both conventions `σ ∈ {sliding, no sliding}`. A DAG `G` is *single-sink*: one sink, every
vertex an ancestor of it. `p_σ(G)` is the least peak (maximum number of pebbles over the run) of a run from the empty configuration that
puts a pebble on the sink; recomputation is allowed and sources can be pebbled at any time. A vertex `m ≠ sink` is a *cut vertex*
(sibling Setting) when every vertex is an ancestor of `m`, `m`, or a descendant of `m`, and no ancestor of `m` has a descendant of `m` as a
successor. (The source of a single-source DAG is a cut vertex: `G1` is one vertex.) Then `V1 = {m} ∪ anc(m)`, `V2 = {m} ∪ desc(m)`,
`G1 = G[V1]` (sink `m`), `G2 = G[V2]` (`m` read as a source), `V1 ∩ V2 = {m}`, `V1 ∪ V2 = V`. Put `V2' = V2 ∖ {m}`.

**Threshold game.** Fix an integer `c ≥ 1`. The *threshold game* `Γ_σ(G2; c; k)` is played on `G2`: configurations are subsets of `V2` with at
most `k` pebbles, starting from `∅`; the moves are the moves of `G2` (place a vertex whose `G2`-predecessors are all pebbled, remove a pebble, and
with sliding move a predecessor's pebble onto a vertex), except that **`m` may be placed on a configuration `C` only if `|C| + c ≤ k`**. The goal is a
configuration containing the sink. `T_σ(G2; c)` is the least `k` for which the goal is reachable. (For `c = 0` it is the ordinary game.)
Intuition: `c` is what it costs to rebuild `m` from nothing, so `m` can be re-created only when the other pebbles leave room for that work.

## Results

1. **(Series reduction; proved; formalized.)** Let `G` be single-sink with a cut vertex `m`, and `c = p_σ(G1)`. For every `k`:
   `G` has a run of peak at most `k` that pebbles its sink **iff** `c ≤ k` and `Γ_σ(G2; c; k)` reaches the sink. Hence
   `p_σ(G) = T_σ(G2; c)`, and in particular `p_σ(G1 · G2)` depends on `G1` only through the number `p_σ(G1)` (*replacement*).
   The sibling sandwich `max(p(G1), p(G2)) ≤ p(G) ≤ max(p(G1), p_pin(G2; m))` follows (Corollary 2); both of its inequalities can be strict, and
   `T` is the exact value.
2. **(Block algorithm; proved from 1.)** For a single-sink DAG with cut vertices `m_1, …, m_r` in series order, let `B_1 = G[{m_1} ∪ anc(m_1)]`,
   `B_i = G[(desc(m_{i-1}) ∪ {m_{i-1}}) ∩ (anc(m_i) ∪ {m_i})]` and `B_{r+1} = G[{m_r} ∪ desc(m_r)]`. With `c_1 = p_σ(B_1)` and
   `c_{i+1} = T_σ(B_{i+1}; c_i)` (the threshold game with source `m_i`) one has `p_σ(G) = c_{r+1}`. The work is one exhaustive game per block, so
   the running time is `Σ_i O(2^{|B_i|} |B_i|²)`: polynomial whenever every block has `O(log n)` vertices (and exponential only in the size of the
   largest series-irreducible block). For series-parallel DAGs the blocks are the parallel compositions between consecutive cut vertices.
   Example: the stacked transformer DAG `T(L,H)` has blocks of `4H + 4` and `6` vertices, so `p(T(L,H))` is obtained in time linear in `L`; this reproduces the
   sibling Result 4 values for `H ≤ 3`, `L ≤ 12` and `(H,L) = (1,40)` (481 vertices) without the specialised argument.
3. **(Negative results; finite computations.)** (a) A natural conjecture for parallel compositions, "finish the components one at a time keeping the
   sink-predecessor set of each", is a valid upper bound, exact on every parallel-rooted series-parallel DAG with at most seven vertices (917 graphs), and
   fails on 4 of 4,773 at eight vertices and 60 of 30,957 at nine; a two-stage retention version repairs all but two of these 64 graphs, so a bounded number of
   retention stages does not capture the optimum. (b) Complete census: the recompute number is strictly below the one-shot number on 2, 25, 221, 1,778, 13,898 and
   107,293 of the 38, 208, 1,220, 7,592, 49,006 and 325,686 series-parallel DAGs with 5, …, 10 vertices. (c) See Result 5: `p = p_s + 1` is a theorem (proved below and in Lean), consistent with the finite checks on every
   series-parallel DAG with at most ten vertices and on about 7,000 random single-sink DAGs with at most eleven vertices.
5. **(Sliding saves exactly one pebble; proved; formalized; known in the literature.)** Let `G` be any DAG (acyclicity and a single sink are not used) whose target vertex `t` has a predecessor, and suppose the game without sliding can pebble `t`. Then `p(G) = p_s(G) + 1`. (For a single vertex `p = p_s = 1`.)
4. **(Not resolved.)** No polynomial algorithm for parallel compositions and no hardness reduction was found. Open problems below.

## Proofs

Notation for a run: configurations `C_0 = ∅, C_1, …`; "peak ≤ k" means all `|C_t| ≤ k`. For a configuration `D` of `G` write `S1(D) = D ∩ V1` and
`S2(D) = D ∩ V2'`; these are disjoint, `|S1(D)| + |S2(D)| ≤ |D|`. A *small `G1`-run* is a run of `G1` from `∅` all of whose configurations have fewer than `c` pebbles. By
minimality of `c = p_σ(G1)`, **no small `G1`-run puts a pebble on `m`** (it would be a run of peak `≤ c − 1` reaching the sink of `G1`). Also `c ≥ 1`.
Predecessor sets: for `v ∈ V1` all predecessors lie in `V1` (`V1` is predecessor-closed); for `v ∈ V2'` all predecessors lie in `V2`, and `G2`
and `G` have the same predecessors of `v`.

**Proof of Result 1, direction "⇐" (a threshold run is a run of `G`).** Let `E_0 = ∅, …, E_T` be a run of `Γ_σ(G2; c; k)` with the sink in `E_T`. We show by induction that each
`E_t` is reachable in `G` from `∅` with peak `≤ k`. A removal, a placement of `v ≠ m`, and a slide are legal moves of `G` (the predecessors of `v ≠ m` are the same in `G2` and `G`, and
`v` is not a source of `G2` when it is slid onto), with the same sizes. A placement of `m` on `C` with `m ∉ C` and `|C| + c ≤ k`: since `C ⊆ V2` and `m ∉ C`, `C ∩ V1 = ∅`. Take a run `F_0 = ∅, …, F_s` of `G1` of peak `≤ c`
with `m ∈ F_s`. Then `C ∪ F_0, …, C ∪ F_s` is a run of `G` (moves inside `V1` have the same legality in `G`; the sets are disjoint so `|C ∪ F_j| = |C| + |F_j| ≤ |C| + c ≤ k`). Remove all of `F_s ∖ {m}`
(sizes only decrease) to reach `C ∪ {m}`. ∎

**Proof of Result 1, direction "⇒" (simulation).** Let `D_0 = ∅, …, D_T` be a run of `G` with peak `≤ k` and sink `∈ D_T`. Then `c ≤ k` by Lemma A (sibling: the restriction to `V1` of the prefix up to the
first pebbling of `m` is a run of `G1`). We build a run `E_0 = ∅, …` of `Γ_σ(G2; c; k)` with the following invariant `Inv(D, E)`, where `E ⊆ V2`:

* (a) `E ∖ {m} = S2(D)`;
* (b) `m ∈ D ⇒ m ∈ E`;
* (c) `m ∈ E ⇒ S1(D) ≠ ∅`;
* (d) `m ∉ E ⇒ S1(D)` is reached by a small `G1`-run;
* (f) `m ∉ E` and `S1(D) ≠ ∅` `⇒ |S2(D)| + c > k`.

Consequences: `|E| = |S2(D)| + [m ∈ E] ≤ |S2(D)| + |S1(D)| ≤ |D| ≤ k` (by (c)); and at the end `E` contains the sink (it lies in `V2'`, so in `S2(D_T) = E ∖ {m}`).
`Inv(∅, ∅)` holds. Suppose `Inv(D, E)` and `D → D'` is a move of `G` with `|D'| ≤ k`. We first move `E` to a configuration `E_0` of the threshold game satisfying (a) and (c) for `D'`
(and `(b)` or `(d)` as stated in the cases), and then perform the *arming step* described after the cases.

*Placement of `v`.* If `v ∈ V1`: `S1' = S1 ∪ {v}`, `S2' = S2`; put `E_0 = E`. If `m ∈ E` nothing else is needed; if `m ∉ E`, `S1'` is reached by the small `G1`-run for `S1` followed by the placement of `v`
(legal in `G1`; its predecessors lie in `D ∩ V1 = S1`) provided `|S1'| < c`, which the arming step below guarantees. If `v ∈ V2'`: `E_0 = E ∪ {v}` is a legal move of the threshold game: `v ∉ E` by (a);
its predecessors are in `S2 ⊆ E` or equal `m ∈ D`, hence `∈ E` by (b); and `|E_0| ≤ k`: if `m ∈ E` then `|E_0| = |S2| + 2 ≤ |S2| + |S1| + 1 = |S2'| + |S1'| ≤ |D'|` since `S1 ≠ ∅` by (c); if `m ∉ E` then `|E_0| = |S2| + 1 ≤ |D'|`.
*Removal of `u`.* If `u ∈ V2'`: `E_0 = E ∖ {u}` (`u ∈ E` by (a)). If `u ∈ V1`: `S1' = S1 ∖ {u}`; if `m ∈ E` and `S1' = ∅` put `E_0 = E ∖ {m}` (removal of `m`), otherwise `E_0 = E`; for `m ∉ E`
the small `G1`-run for `S1` extends by the removal.
*Slide `u → v`* (sliding only, `u` a predecessor of `v`, all predecessors in `D`). If `v ∈ V1` then `u ∈ V1` and this is the placement-plus-removal inside `V1` analysed above with `E_0 = E` (the small `G1`-run extends by the slide; the size is `|S1'| = |S1|`).
If `v ∈ V2'` and `u ∈ V2'`: `E_0 = (E ∖ {u}) ∪ {v}` (a slide of the threshold game). If `v ∈ V2'` and `u = m` (so `m ∈ D`, hence `m ∈ E`): `S1' = S1 ∖ {m}`, `S2' = S2 ∪ {v}`; if `S1' = ∅` slide `m → v` in the threshold game,
`E_0 = (E ∖ {m}) ∪ {v}`; otherwise place `v` on `E` keeping `m`, `E_0 = E ∪ {v}`, of size `|S2| + 2 ≤ |S2| + 1 + |S1'| ≤ |D'|` (here `|S1'| ≥ 1`).

*Arming step.* After the move put `E' = E_0` unless `m ∉ E_0`, `S1(D') ≠ ∅` and `|S2(D')| + c ≤ k`; in that case put `E' = E_0 ∪ {m}`, which is a legal placement of `m` in the threshold game
(`|E_0| = |S2(D')|` by (a), so `|E_0| + c ≤ k`, and `|E'| ≤ k` since `c ≥ 1`). Verification of `Inv(D', E')`. (a), (c) hold by construction (after arming `S1(D') ≠ ∅`). (f): if `m ∉ E'` then arming did not apply, so for `S1(D') ≠ ∅`
we have `|S2(D')| + c > k`. (d): if `m ∉ E'` and `S1(D') = ∅` it is the empty run (`c ≥ 1`); if `S1(D') ≠ ∅` then by (f) `|S1(D')| ≤ |D'| − |S2(D')| ≤ k − |S2(D')| < c`, and the small `G1`-run is the one inherited from `D` as in the cases above (when `m ∈ E`
and the move empties `S1`, the empty run). (b): if `m ∈ D'` and `m ∉ E'` then `S1(D')` is reached by a small `G1`-run (from (d)) and contains `m`, which is impossible. This completes the induction. ∎

(The point of the arming rule: the run of `G` may let `S2` grow while `S1` is built; the threshold game instead places `m` as early as the threshold allows, namely at the first time in the current build-up with `|S2| + c ≤ k`.
One then keeps the single pebble `m` instead of the partial `G1`-structure, which is never more expensive (`S1 ≠ ∅`). A partial build-up that never meets the threshold cannot contain `m` by minimality of `c`.)

**Corollary 2 (sibling Result 1 recovered).** `p_σ(G2) ≤ T_σ(G2; c)` (a threshold run is a run of `G2`), `c ≤ T`, and `T ≤ max(c, p_{σ,pin}(G2; m))` (a pinned run from `{m}` is a threshold run after placing `m` first, which needs `k ≥ c`). With Result 1, `p_σ(G) = T_σ(G2; c)` lies
between `max(c, p_σ(G2))` and `max(c, p_pin)`.

**Proof of Result 2.** Let `G^{(i)} = G[{m_i} ∪ anc(m_i)]`, so `G^{(1)} = B_1`. It is single-sink with sink `m_i`, `m_{i-1}` is a cut vertex of `G^{(i)}`
(every vertex of `G^{(i)}` that is a descendant of `m_{i-1}` in `G` is one in `G^{(i)}`, because every vertex of a path to it is an ancestor of it, and the crossing condition is inherited), and for this cut vertex `G1 = G^{(i-1)}`, `G2 = B_i`. Result 1 gives
`p_σ(G^{(i)}) = T_σ(B_i; p_σ(G^{(i-1)}))` with source `m_{i-1}`. Induction yields `p_σ(G) = p_σ(G^{(r+1)}) = c_{r+1}`. The threshold game on a block is an exhaustive search over at most `2^{|B_i|}` configurations (for each candidate `k ≤ |B_i| + c`). ∎

**Remark (why the sibling proofs of Result 4 do not become obsolete).** Result 2 recovers the numbers but needs the blocks to be small; the closed form for all `H` is Result 4.

**Proof of Result 5.** `p_s ≤ p - 1` is the claim (`p ≤ p_s + 1` is the sibling's simulation of a slide by a placement and a removal). Let `k = p ≥ 1` and take a run without sliding of peak `k` ending in a configuration `D ∋ t`. Every configuration of size `k` is entered by a placement of some `v` onto a configuration `D0` of size `k - 1` (sizes only grow by placements and `∅` has size 0), and, unless it is the last configuration, is left by a removal of some `u` (a placement would give size `k + 1`). Replace the three configurations `D0, D0 + v, (D0 + v) - u` by: if `u = v`, nothing (`D0` itself); if `u` is a predecessor of `v`, the slide `u → v` from `D0` (size `k - 1`); otherwise remove `u` from `D0` and then place `v` (the predecessors of `v` lie in `D0` and differ from `u`; sizes `k - 2`, `k - 1`). The configuration after the window is unchanged and every new configuration has size `≤ k - 1`; distinct peak configurations have disjoint windows. If the last configuration `D = D0 + v` has size `k` and `t ∈ D0`, stop at `D0`; otherwise `v = t` and, as `t` has a predecessor `u ∈ D0`, the slide `u → t` from `D0` ends in a configuration with `t` and `k - 1` pebbles. So `p_s ≤ k - 1`. ∎ The argument is the folklore one; van Emde Boas and van Leeuwen, *Move rules and trade-offs in the pebble game* (1979), are cited (secondary source: arXiv 2401.10579, which attributes to them that the cost differs by exactly one for every DAG with an edge; their paper itself was not read). So this is not new; the Lean statement is the contribution.

## Verification

Code: `solved/sp_pebbling.py`. `sp_trees(n)` lists every two-terminal series-parallel simple DAG on `n` vertices exactly once (canonical decomposition trees: series nodes are ordered chains of
non-series children, parallel nodes are multisets of non-parallel children with at most one single edge; the counts 1, 2, 8, 38, 208, 1,220, 7,592, 49,006 for `n = 2..9` match the sibling census where it is complete, `n ≤ 6`).
`threshold_pebbling_number` solves the threshold game, `series_block_pebbling_number` is Result 2, `pebbling_number_exact` an exhaustive search, `sequential_component_bound` and `two_phase_component_bound` are the refuted conjectures.

Tests (`tests/test_sp_pebbling.py`): generator counts and pairwise non-isomorphism (`n ≤ 6`); `T(G2; 0) =` the ordinary game on 60 random rooted DAGs; monotonicity in `c`; **Result 2 against exhaustive search on every
series-parallel DAG with at most eight vertices (9,069 graphs, both conventions)**, on 40 random nine-vertex ones (own search) and 6 nine-vertex ones against the older `dag_pebbling` search; Result 1 (`p(G) = T(G2; p(G1))`, with `G1`, `G2`
random non-series-parallel DAGs glued at a vertex, both conventions); the replacement corollary against stars of equal pebbling number; transformer DAGs `T(L,H)` for `H ≤ 3`, `L ≤ 12` (values `H + 3` and `H + 4`); invalid arguments.
Certificate: `checks/sp_recompute_pebbling.py`.

Additional runs not stored in the repository (research code; reproducible from the generator): a C re-implementation of the exhaustive search (reachability over subsets, both conventions) and of the one-shot dynamic program over all 325,686 ten-vertex series-parallel DAGs gave the counts of Result 3(b)
and no instance with one-shot below recompute or with `p ≠ p_s + 1`. A scratch Python test of Theorem 1 itself (before the module existed) found 0 mismatches on all 42,854 series-composed series-parallel DAGs with `n ≤ 9` and both conventions.

### Series-parallel census (complete per vertex count; recompute against one-shot with sliding)

| n | classes | recompute < one-shot |
|---|---|---|
| 2 | 1 | 0 |
| 3 | 2 | 0 |
| 4 | 8 | 0 |
| 5 | 38 | 2 |
| 6 | 208 | 25 |
| 7 | 1,220 | 221 |
| 8 | 7,592 | 1,778 |
| 9 | 49,006 | 13,898 |
| 10 | 325,686 | 107,293 |

(The sibling table counted graphs with at most nine edges and was complete only up to six vertices; this table counts every isomorphism class by vertex number. The `n ≤ 8` rows are reproduced by `checks/sp_recompute_pebbling.py`; `n = 9, 10` come from the unstored C run.)

## Exploratory results (finite computations; not theorems)

**Parallel compositions.** For a parallel composition `A_1 ∥ … ∥ A_q` of series components with sink-predecessor sets `P_i`, `sequential_component_bound` finishes the components one at a time keeping each `P_i`;
the value `min over orders max_i (Σ_{j before i} |P_j| + d_i)` (`d_i` = least peak to pebble all of `P_i` from empty; plus the sink step) is an upper bound. It equals the exact optimum on all 917 parallel-rooted series-parallel DAGs with at most 7 vertices and fails on 4 of 4,773 (8 vertices) and 60 of 30,957 (9 vertices).
The 8-vertex failures keep a smaller summary of a component (e.g. only the expensive vertex `4` of a component whose other sink-predecessor `1` is rebuilt from the source just in time). `two_phase_component_bound` (retain a subset `R_i ⊆ P_i`, extend to `P_i` in a second stage) fixes the four 8-vertex graphs and 58 of the 60 nine-vertex ones;
it fails on the two nine-vertex graphs, one of which is `0>1 0>2 0>3 0>6 0>7 1>3 2>3 3>4 3>5 4>8 5>8 6>7 7>8` (`p_s = 3`, both bounds `4`). So the optimum interleaves more than two stages; the interface a component presents to a parallel context carries
more than one number (e.g. its value with and without a held source), and no recurrence on it was found.

**Sliding versus no sliding.** (Now Result 5, a theorem.) `p = p_s + 1` held for every series-parallel DAG with at most ten vertices (all 385,000-odd of them; `n ≤ 8` by the Python check, `n = 9, 10` by the C run) and on about 7,000 random single-sink DAGs with at most eleven vertices (4,000 with at most eight vertices and 3,075 including all with at most five). The inequality `p ≤ p_s + 1` is proved (sibling `Dag.Feasible.sl_to_nosl`); equality is proved in Result 5.

**Interface growth (Myhill-Nerode experiment; finite, not a theorem).** Two components `A, A'` (two-terminal series-parallel DAGs on the same terminals) are interchangeable in parallel blocks iff `T(A ∥ X; c) = T(A' ∥ X; c)` for every context `X` and every `c`. Testing only contexts `X` with at most six vertices and `c = 1, …, 6` (sliding, exact threshold game in C), the number of distinct behaviours among components with exactly `n = 2, …, 8` vertices is `1, 2, 5, 11, 24, 43, 67` (68 over all components with at most 8 vertices, 9,069 of them); these are lower bounds for the true numbers (a larger context set can split classes). The increments `1, 3, 6, 13, 19, 24` do not show exponential growth in this range, but the range is far too short to separate polynomial from exponential growth, and the context set is bounded. Restricting contexts to *fans* (parallel paths of two edges, i.e. holding `j` extra pebbles) gives only `1, 2, 4, 8, 13, 22` classes for `n = 2, …, 7`, and restricting to parallel compositions of paths `1, 2, 4, 8, 15, 25`, against `1, 2, 5, 11, 24, 43` for all contexts up to six vertices: **a profile of the form "peak as a function of the number of extra held pebbles" is not a sufficient interface** (a refutation of that candidate, again at these sizes). The experiment code is not stored (a context-by-component grid fed to a C threshold solver); it is reproducible from `sp_trees`, `sp_tree_dag` and `threshold_pebbling_number`.

**Trivial parametrised bound.** For a fixed peak `k` the threshold game on a block `B` has at most `Σ_{j ≤ k} C(|B|, j)` configurations, so `T(B; c) ≤ k` is decidable in time `|B|^{O(k)}`; with Result 2 this gives time `n^{O(p)}` for the whole DAG (polynomial for bounded `p`, quasi-polynomial for `p = O(log n)`, the latter agreeing with the sibling Observation 6). Nothing better than this exhaustive bound is claimed; no hardness reduction was found either.

**Why the usual hardness gadgets do not transfer.** (A heuristic, not a theorem.) Weighted one-shot hardness on pumpkins encodes weights as vertex weights. A weight-`w` vertex replaced by `w` parallel unit vertices between the same neighbours (a fan) can be dropped and rebuilt from its predecessor when recomputation is allowed, so the retention that carries the
weight disappears; and the series reduction above shows that an arbitrarily complicated prefix acts on its continuation only through one integer.

## Open problems

1. **The motivating problem.** Polynomial-time algorithm or NP-/PSPACE-hardness for the unit-weight recompute pebbling number of two-terminal series-parallel DAGs. Result 2 reduces it to *parallel compositions with a thresholded source*, i.e. to computing `T_σ(B; c)` for series-irreducible blocks `B = A_1 ∥ … ∥ A_q`. Whether the interface of a component is a polynomial-size object is open (see the failure of the bounded-stage retention models).
2. A series reduction **inside** a parallel component (a cut vertex of a component is not a cut vertex of the whole DAG; replacement of a component prefix by a gadget with equal pebbling number fails when the shared source is held, so more than one number is needed).
3. (`p = p_s + 1` is now Result 5.) A closed form for `T_σ` of a parallel composition of paths with chords.
4. Weighted versions: Theorem 1's proof uses unit weights only through `|C|`; a weighted analogue (re-placement cost `c` replaced by the weighted pebbling number of `G1`) was not worked out, and with weights the one-shot hardness of Jin et al. suggests blocks themselves are hard.

## Novelty and prior work

Novelty: **mixed**.

* *Known / not new:* the game and its PSPACE-completeness (Gilbert, Lengauer and Tarjan, *The pebbling problem is complete in polynomial space*, SIAM J. Comput. 9, 1980); one-shot register allocation NP-complete (Sethi, *Complete register allocation problems*, SIAM J. Comput. 4, 1975); trees polynomial (Sethi and Ullman; Ershov); weighted one-shot pebbling strongly NP-complete on out-trees and pumpkins and FPT in the maximum out-degree on series-parallel graphs (Jin, Purohit, Svitkina, Vee and Wang, *New Tools for Peak Memory Scheduling*, arXiv 2312.13526, abstract and search summaries only; no recomputation); series-parallel peak-memory scheduling in a one-consumer model is polynomial (Kayaaslan, Lambert, Marchal and Uçar, *Scheduling series-parallel task graphs to minimize peak memory*, Theoretical Computer Science 707, 2018; abstract only); quasi-polynomial time for treewidth-two DAGs of bounded in-degree follows from the `O(k log n)` pebble bound of Kumar, Purohit, Svitkina, Vee and Wang (*Efficient Rematerialization for Deep Networks*, NeurIPS 2019; sibling Observation 6); the cut-vertex sandwich is the sibling Result 1.
* *Closest recent work (found in this search, 2026):* Fomin, Koryabkin and Sheludko, *Peak-Memory Schedules You Can Trust: Exact Realization, Certified Optimality, and the Limits of Recomputation for Inference* (arXiv 2610.23328, October 2026; main text read up to its appendix G; the part after about 100,000 characters was only skimmed for the relevant statements). In a weighted model where each vertex may be computed at most `K` times, peak feasibility is strongly NP-complete for every fixed uniform cap `K ≥ 1` already at treewidth two (reduction from weighted one-shot pumpkins), minimum recomputation work under cap 2 on two-terminal series-parallel DAGs of out-degree two is a knapsack problem, caps given in binary are PSPACE-complete, and with the cap, the treewidth and the memory bound as parameters minimum work is fixed-parameter tractable. That does **not** settle the unit-weight, unlimited-recomputation game of this entry (weights and a fixed cap are essential in their hardness proof), and the paper does not discuss a series reduction of the present kind.
* *New, to the author's knowledge:* Theorem 1 (exact series reduction, the threshold game), its replacement corollary, and the block algorithm of Theorem 2, in the exact form above; the complete per-vertex-count census; the recorded failures of the retention bounds. No earlier statement was found; the search was limited (below), the theorem is elementary, and priority is not claimed.
* *Not the same problem:* classical graph pebbling (Lewis, Cusack and Dion on reachability and solvability in planar and outerplanar graphs) and red-blue / cumulative-cost pebbling; reversible pebbling is polynomial on trees (*Pebbling Meets Coloring: Reversible Pebble Game On Trees*, arXiv 1604.05510). Rematerialisation systems (Checkmate, arXiv 1910.02653; Moccasin, arXiv 2304.14463, ICML 2023; Beaumont et al., arXiv 1911.13214, exact on chains; Rockmate, arXiv 2307.01236) solve scheduling exactly by integer or constraint programming or by chain dynamic programs; none states a complexity result for series-parallel DAGs.

Dated search record (2026-12-07): web searches for pebbling of series-parallel, treewidth-bounded and outerplanar graphs with recomputation; for reversible and black-white pebbling on series-parallel graphs; for rematerialisation and register allocation on series-parallel graphs (2015-2026);
the abstract or text of arXiv 2312.13526 (via search summaries), arXiv 2610.23328 (fetched), arXiv 2409.03898 (fetched; red-blue pebbling with several processors, no series-parallel statement), arXiv 2610.09434 (fetched; spooky pebbling on binary trees, not relevant), and the Kayaaslan et al. record. Not opened: Hertel and Pitassi (black-white pebbling PSPACE-complete, SIAM J. Comput. 2010), Chan (arXiv 1707.06343, arXiv 2305.19104),
Austrin, Pitassi and Wu (arXiv 1109.4910), arXiv 2502.12499 (chain checkpointing), arXiv 2608.06443 (blue pebbling in Resolution), and the full texts of the rematerialisation papers. No polynomial algorithm or hardness proof for the unit-weight recompute number of series-parallel DAGs was found; absence from a handful of searches is not proof of absence.

## Scope and limitations

* Theorem 1 is for single-sink DAGs with a cut vertex, unit weights, both conventions, any DAG (not only series-parallel). It says nothing about how to solve the threshold game on a parallel block other than exhaustively.
* The block algorithm is exponential in the largest series-irreducible block; no statement is made for DAGs with large irreducible blocks.
* Lean covers Theorem 1, the replacement corollary and the formula `p(G) = sInf {k | …}`; the block algorithm (Result 2), its complexity statement, and all finite computations are not formalized. See [FORMALIZATION.md](FORMALIZATION.md).
* The census rows `n = 9, 10` come from research code that is not stored here; the Python check covers `n ≤ 8` for the comparison with one-shot, for `p = p_s + 1` and for Result 2.

## Disclosure

Drafted with AI assistance (Claude). The proofs, code and Lean formalization were written by the assistant; the finite checks were run by it. No independent human review of the proofs has taken place.
