# Formalization notes: `transformer-dag-pebbling`

- **Module:** [`formal/Formal/Stats/TransformerPebbling.lean`](../../formal/Formal/Stats/TransformerPebbling.lean)
  (imports the submodules in `formal/Formal/Stats/TransformerPebbling/`:
  `Game`, `Restrict`, `Series`, `Transformer`, `Schedule`, `Result4`, `OneShot`, `OneShotLower`, `Sim`,
  `SimTransformer`, `OneShotUpper`, `Residual`, `Decomp`, `Decomp2`, `Decomp3`, `Cut`, `Strict`, then the chain `Census`, `CensusCheck1…4`, `CensusChecks`, `CensusFinal`, `CensusGlue`, `CensusRowsU1…2`,
  `CensusRows`, `CensusComplete`, `CensusDersU1…4`, `CensusDers`, `CensusRealize`, `CensusInv`, `CensusKeysU1…4`,
  `CensusKeys`, `CensusDistinct`; generated: `CensusData`, `CensusGlueData` and every `…Check…`, `…U…` and assembling
  module; the chain is imports only, so the heavy kernel checks never run concurrently)
- **Namespace:** `Formal.Stats.TransformerPebbling`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## Definitions

- `Dag V`: vertex set, immediate-predecessor map, sink. `Dag.Step G sl keep C C'` is one move (place with all
  predecessors pebbled, sources always placeable; remove; and, when `sl = true`, slide a predecessor's pebble onto
  the new vertex); `keep` is a set of pinned pebbles that may be neither removed nor slid.
  `Dag.Reach G sl keep P C D` is a run from `C` to `D` all of whose configurations satisfy `P`; with
  `P = (card ≤ k)` this is a run of peak at most `k`. `Dag.feasible_iff_run` shows that `Feasible G sl k`
  (a run from `∅` of peak at most `k` that pebbles the sink) is exactly the sequence formulation of the manuscript.
  `pebblingNumber G sl` is `p_s` (`sl = true`) or `p` (`sl = false`) as an `sInf`; `pinnedNumber G sl m`
  is `p_pin(G; m)` (run from `{m}`, `m` never removed or slid).
- One-shot model: `OrderOK` (a topological order with the manuscript's step costs: live weight `L`, cost
  `L + w v`, or `max L (L - f + w v)` with sliding), `OneShotFeasible G sl w k`, `OneShotFeasiblePin`,
  `oneShotNumber` (`π`, `π_s`) and `oneShotPinned` (`π(G; w; pin m)`).
- `Dag.Wf` (finite, acyclic by a rank function, predecessors inside the vertex set), `Dag.SingleSink`
  (every vertex is the sink or an ancestor of it), `Dag.IsCut G m` (the manuscript's cut vertex), `Dag.G1`,
  `Dag.G2` (`G[V1]` with sink `m`; `G[V2]` with `m` read as a source).
- `TV`, `tpred H`, `InV L H`, `transformerDag L H`: the stacked transformer DAG `T(L, H)`. Index shift:
  `inp n` is `x_n`; the manuscript's block `b` is the block with index `b - 1` here (reading `inp (b-1)`,
  producing `inp b`); heads are `0, …, H-1`. `residualDag L m` is the residual chain `R(L, m)`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| Lemma A | `Dag.lemmaA` (core: `Dag.Reach.restrict`, `Dag.IsRestr`, `Dag.Step.restrict`) | A run of `G` (any `keep`, any size predicate `P`) restricts to a predecessor-closed `W` as a run of `G[W]`; consecutive equal restrictions are merged (`Reach` has no stuttering moves), and `|C ∩ W| ≤ |C|` is `Dag.card_rs_le`. |
| Lemma A′ | `Dag.lemmaA'` (instance `Dag.restr2`) | For a cut vertex `m` of a `Wf` DAG, a run of `G` restricts to `V2` as a run of `G2` (with `m` a source; placements of `m` and slides onto `m` restrict to placements). |
| 1 (sandwich) | `Dag.series_sandwich` (parts: `Dag.sandwich_lower`, `Dag.sandwich_upper`) | `SingleSink G`, `IsCut G m`, both conventions: `max (p G1) (p G2) ≤ p G ≤ max (p G1) (p_pin(G2; m))`, with `p` and `p_pin` as `sInf`; existence of the values is proved (`Dag.Wf.exists_feasible`, `Dag.Wf.exists_feasiblePin`). |
| 2 (one-shot decomposition) | `Dag.oneshot_decomposition` (feasibility form), `Dag.oneshot_decomposition_number` | `SingleSink G`, `IsCut G m`, arbitrary `w : V → ℕ`, both conventions: `OneShotFeasible G sl w k ↔ OneShotFeasible G1 sl w k ∧ OneShotFeasiblePin G2 sl w m k` for every `k`, and `π(G; w) = max (π(G1; w), π(G2; w; pin m))`. |
| 3, `π ≥ p` | `Dag.oneshot_ge_recompute` | Unit weights, both conventions, sink in the vertex set: a one-shot order of cost `≤ k` gives `Feasible G sl k` (so `p ≤ π`, `p_s ≤ π_s`). |
| 3, residual chain | `residual_pebbling`, `residual_oneshot` | For `L, m ≥ 1`: `IsLeast` of `2` (sliding) and `3` (no sliding) for the recompute game, and the same for the one-shot model. |
| 4, `p_s` | `transformer_pebbling_slide`, `pebblingNumber_transformer_slide` | For all `L, H ≥ 1`: least feasible peak with sliding is `H + 2` if `L = 1`, `H + 3` if `L ≥ 2`. |
| 4, `p` | `transformer_pebbling_noslide`, `pebblingNumber_transformer_noslide` | Least feasible peak without sliding is `p_s + 1`; and `p = p_s + 1` as numbers. |
| 4, `π_s`, `π` | `oneshot_transformer_slide`, `oneshot_transformer_noslide`, `oneShotNumber_transformer_slide`, `oneShotNumber_transformer_noslide` | For all `L, H ≥ 1`, unit weights: `π_s = H + 3`, `π = H + 4`. |
| 4, comparison | `oneshot_vs_recompute` | `L = 1`: `π = p + 1` in both conventions; `L ≥ 2`: `π = p`. |
| 4, head lemma | `head_lemma`, `exists_head` | The indices `V < U < T`, head `j*`, the `H + 2` set `headSet` of block `b` pebbled before move `V`, and the "`a_{j*}` or `o_b` pebbled on `[V, T-1]`" property (0-based move indices). |
| 4, lower bounds | `lb_one`, `lb_two`, `oneshot_transformer_lower` | `L ≥ 1`: `H + 2` / `H + 3`; `L ≥ 2`: `H + 3` / `H + 4` (recompute); `H + 3` / `H + 4` (one-shot). |
| 4, upper bounds | `feasible_slide_succ`, `feasible_slide_one`, `Dag.Reach.sl_to_nosl`, `oneshot_transformer_upper` | Explicit schedules for all `L, H`: `H + 3` (any `L ≥ 1`), `H + 2` for `L = 1`; no sliding by place-then-remove (`+1`); one-shot orders of cost `H + 3` / `H + 4`. |
| 1, cut vertices of `T(L,H)` | `transformer_singleSink`, `transformer_isCut` | For `H ≥ 1`: `T(L,H)` is a `SingleSink` DAG and `inp c` is an `IsCut` vertex for every `c < L`. |
| 1, strictness (upper) | `strict_upper_T11`, `pinned_T11`, `lb_pinned`, `feasiblePin_T11` | `T(1,1)` cut at `x_0`: `p_s = 3`, `p_s,pin(G2; x_0) = 4` (`IsLeast`; lower bound from the head lemma with the pinned pebble counted, upper bound an explicit pinned schedule), and `p_s < max (p_s G1) (p_s,pin G2)`. |
| 1, strictness (lower) | `strict_lower_T21`, `G1_T21`, `feasible_G2_T21`, `lb_G2_T21` | `T(2,1)` cut at `x_1`: `G1` is literally `T(1,1)` (`p_s = 3`), `G2` is a copy of `T(1,1)`: an explicit index shift (`Dag.Reach.map_inj`, `tshift`) gives `p_s(G2) ≤ 3`, and the inverse shift `untshift` (`Dag.Reach.map_injOn`, injective on the vertex set only) transports `lb_one` to `H + 2 ≤ k` for every feasible `k`, so `p_s(G2) = 3` exactly; `p_s(T(2,1)) = 4`, hence `max < p_s`. |
| 5, census values | `Census.census_numbers`, `Census.pebbling_eq`, `Census.oneshot_eq`, `Census.census_gain_slide`, `Census.census_gain_noslide`, `Census.census_length`, `Census.census_gain_semantic` | For each of the 1397 listed DAGs `G` (`Census.cdag`: vertices `< n`, predecessor masks, sink `n - 1`) and both conventions, `pebblingNumber G sl = p` and `oneShotNumber G sl 1 = π` for the listed `p`, `π`. Upper bounds: an explicit schedule (`Census.runM`, `upper_sound`: it yields `Reach`) and an explicit order (`runO`, `oneshot_upper`: it yields `OrderOK`). Lower bounds: a set of configurations (resp. order ideals) containing `∅`, avoiding the sink (resp. the full set) and closed under every legal move of peak (resp. step cost) at most `p - 1` (`π - 1`), checked by `closedM` / `closedO` and shown sound against `Reach` / `OrderOK` for arbitrary data (`lower_sound`, `oneshot_lower`), plus `feasible_mono`. The generator is untrusted; every check is `decide +kernel` over bitmasks. Counts: `p_s < π_s` on exactly 278 listed DAGs and `p < π` on exactly 278, and `p ≤ π` on all 1397; `census_gain_semantic` turns a listed entry with `p < π` into the inequality between the actual pebbling and one-shot numbers of that DAG. |
| 5, census completeness | `Complete.census_complete` (parts `glue_unique`, `glue_congr`, `closure`, `GlueChk.toGlue`, `cover_tiles`; `CensusGlue`, `CensusComplete`) | `Term` is a series-parallel term (single edge, series or parallel composition); `Realizes t G` says that a labelled two-terminal graph `G` (any labelling) is a glueing (`Glue`: injections of the parts covering `G`, overlapping exactly in the identified terminals, carrying the edges of the parts onto the edges of `G`, parallel edges collapsing) of realizations of the parts. For every term with at most nine leaves and every realization `G`, there is a listed graph `r` with a terminal-preserving isomorphism `tgOf r → G` and at most as many edges as the term has leaves. The finite input is `CensusRows.rows_cover`: for the 1627 ordered pairs of listed graphs with at most nine edges in total, the series and the parallel glueing is, by an explicit witness (`CensusGlueData`, tiled into small kernel evaluations `ru…`), a listed graph. |
| 5, census realizability | `Complete.census_realizable` (`CensusRealize`, `CensusDers.ders_cover`) | Every listed graph `C` is `Realizes t (tgOf C)` for a term `t` with exactly `ecount C` leaves (at most nine): each graph is the series or parallel glueing of two listed graphs with fewer edges and exactly as many edges in total (derivation per graph, kernel checked piece by piece). Together with `census_complete`: up to isomorphism the listed graphs are exactly the realizations of terms with at most nine leaves. |
| 5, census distinctness | `Complete.census_distinct`, `Complete.key_inv` (`CensusInv`, `CensusKeys`, `CensusDistinct`) | `key` (three rounds of colour refinement with summed neighbour colours, vertex count, edge count, colour sum, terminal colours, combined by `Nat.pair`) is invariant under terminal-preserving isomorphism (`key_inv`, for graphs with in-range, repetition-free edge lists); the kernel checks that `key` is strictly increasing along each edge-count bucket (`CensusKeys`), and it determines the edge count. Hence two listed graphs that are isomorphic are equal: the 1397 listed graphs are pairwise non-isomorphic and "1397", "278" count isomorphism classes. |

## Modelling assumptions taken as hypotheses

- Results 1 and 2 are stated for `Dag.SingleSink G` and `Dag.IsCut G m`: finitely many vertices, predecessors inside
  the vertex set, acyclicity via a strictly increasing rank, every vertex the sink or an ancestor of it. The
  manuscript's DAG hypotheses are the same, with acyclicity implicit; the lower bounds in the sandwich need the
  value `p G` to exist, which uses finiteness and acyclicity.
- Result 4 is stated for the vertex set and edges of `T(L, H)` given in PROOF.md; the lower-bound lemmas do not use acyclicity.
- Weights in Result 2 are arbitrary natural numbers; Results 3 and 4 use unit weights as in the manuscript.

## Not formalized

- The strictness remarks are proved for sliding only, as stated in PROOF.md.
- Result 5, what is not covered. (i) "Two-terminal series-parallel DAG" is defined by terms with at most nine edge leaves (the definition of `solved/dag_pebbling.series_parallel_dags`); that every *simple* two-terminal series-parallel DAG with at most nine edges arises from such a term, and the quoted bound of `2n - 3` edges for `n` vertices, are not formalized. (ii) The brute-force tables for `T(L, H)`, the residual-chain table and the stored certificate of `checks/transformer_dag_pebbling.py` are not formalized; the `T(L, H)` values for all `L, H` are Result 4. The one-shot numbers are for unit weights.
- Results 6 and 7 (observations, not theorems) and the open problems.
- The `norm = False` / `mlp = False` variants and the weighted version of Result 4.
- The sentence in the manuscript about the variant in which `x_0` may not be recomputed.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. The census data (`CensusData`, `CensusGlueData`) is generated by `python -m scripts.lean_pebble_census` (CI runs it with `--check`) and is untrusted; the Lean checks `Census.bkt…_ok`, `Complete.row…_ok` use `decide +kernel` (no `Lean.ofReduceBool`). Axiom audit: `formal/FormalTests/Axioms.lean` (generated).
