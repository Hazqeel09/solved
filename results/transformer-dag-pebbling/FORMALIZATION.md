# Formalization notes: `transformer-dag-pebbling`

- **Module:** [`formal/Formal/Stats/TransformerPebbling.lean`](../../formal/Formal/Stats/TransformerPebbling.lean)
  (imports the submodules in `formal/Formal/Stats/TransformerPebbling/`:
  `Game`, `Restrict`, `Series`, `Transformer`, `Schedule`, `Result4`, `OneShot`, `OneShotLower`, `Sim`,
  `SimTransformer`, `OneShotUpper`, `Residual`, `Decomp`, `Decomp2`, `Decomp3`, `Cut`, `Strict`)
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
| 1, strictness (lower) | `strict_lower_T21`, `G1_T21`, `feasible_G2_T21` | `T(2,1)` cut at `x_1`: `G1` is literally `T(1,1)` (`p_s = 3`), `G2` embeds `T(1,1)` by an explicit index shift (`Dag.Reach.map_inj`, `tshift`) so `p_s(G2) ≤ 3`, and `p_s(T(2,1)) = 4`, hence `max < p_s`. |

## Modelling assumptions taken as hypotheses

- Results 1 and 2 are stated for `Dag.SingleSink G` and `Dag.IsCut G m`: finitely many vertices, predecessors inside
  the vertex set, acyclicity via a strictly increasing rank, every vertex the sink or an ancestor of it. The
  manuscript's DAG hypotheses are the same, with acyclicity implicit; the lower bounds in the sandwich need the
  value `p G` to exist, which uses finiteness and acyclicity.
- Result 4 is stated for the vertex set and edges of `T(L, H)` given in PROOF.md; the lower-bound lemmas do not use acyclicity.
- Weights in Result 2 are arbitrary natural numbers; Results 3 and 4 use unit weights as in the manuscript.

## Not formalized

- The exact value `p_s(G2) = 3` for the upper block of `T(2,1)` (only `≤ 3` is proved, which is what strictness needs); the strictness remarks are proved for sliding only, as stated in PROOF.md.
- Result 5 (finite verification: brute-force tables, the series-parallel census) is computational and out of scope; no small instances were encoded (the `T(L,H)` values for all `L, H` of Result 4 subsume the table rows).
- Results 6 and 7 (observations, not theorems) and the open problems.
- The `norm = False` / `mlp = False` variants and the weighted version of Result 4.
- The sentence in the manuscript about the variant in which `x_0` may not be recomputed.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: `formal/FormalTests/Axioms.lean` (generated).
