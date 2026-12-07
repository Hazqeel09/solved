# Formalization notes: `sp-recompute-pebbling`

- **Module:** [`formal/Formal/Stats/SPPebbling.lean`](../../formal/Formal/Stats/SPPebbling.lean)
  (imports `Formal.Stats.TransformerPebbling.Series`, hence `Game` and `Restrict`; the game definitions `Dag`, `Dag.Step`, `Dag.Reach`,
  `Dag.Feasible`, `pebblingNumber` and the cut-vertex setting `Dag.SingleSink`, `Dag.IsCut`, `Dag.G1`, `Dag.G2` are those of the sibling entry and are not redefined).
- **Namespace:** `Formal.Stats.SPPebbling`.
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`. No `sorry`, `axiom`, `native_decide` or other escape hatch;
  `#print axioms` of the main theorems lists only `propext`, `Classical.choice`, `Quot.sound`.

## Definitions

- `TReach H m sl c k C`: the threshold game on `H` (used with `H = G2 G m`) with threshold source `m`, re-placement cost `c` and peak bound `k`: `C` is reachable from `∅` by place (all `H`-predecessors pebbled,
  result of size `≤ k`, and if the vertex is `m` additionally `|C| + c ≤ k`), remove, and (when `sl = true`) slide. `TFeasible H m sl c k` says that some reachable configuration contains `H.sink`.
- `W1 G m = (G1 G m).verts` (`V1`), `W2 G m = {x ∈ (G2 G m).verts | x ≠ m}` (`V2'`).
- `Sim G m sl c k D E`: the simulation invariant (a), (b), (c), (d), (f) of PROOF.md (fields `a`, `b`, `c1`, `d`, `f`, and `sub` for `D ⊆ G.verts`).

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1, direction ⇐ | `treach_to_reach` (with `reach_offset`) | `Wf G`, `IsCut G m`, `Feasible (G1 G m) sl c`: every configuration of `TReach (G2 G m) m sl c k` is reachable in `G` from `∅` with peak `≤ k`. `reach_offset` lifts a run of `G1` of peak `≤ c` on top of a disjoint configuration `C` with `|C| + c ≤ k`. |
| 1, direction ⇒ | `sim_run`, `sim_step`, `sim_finish` | For `Wf G`, `IsCut G m`, `1 ≤ c`, and the hypothesis `hmin` (no run of `G1` from `∅` with fewer than `c` pebbles pebbles `m`): every configuration of a run of `G` of peak `≤ k` is related by `Sim` to a configuration of the threshold game. |
| 1 | `series_reduction` | `SingleSink G`, `IsCut G m`, any `sl` and `k`: `Feasible G sl k ↔ pebblingNumber (G1 G m) sl ≤ k ∧ TFeasible (G2 G m) m sl (pebblingNumber (G1 G m) sl) k`. The hypothesis `hmin` is derived from the definition of `pebblingNumber` as an `sInf`, and `1 ≤ c` from the sink being pebbled. |
| 1, number form | `pebblingNumber_eq_threshold` | `pebblingNumber G sl = sInf {k | pebblingNumber (G1 G m) sl ≤ k ∧ TFeasible (G2 G m) m sl (pebblingNumber (G1 G m) sl) k}`. |
| 1, replacement | `series_replacement` | Two single-sink DAGs with cut vertices `m = m'`, equal `G2` and equal `pebblingNumber (G1 · ·) sl` have the same `Feasible · sl k` for every `k`. |

## Result 5 (sliding saves exactly one pebble)

Module `formal/Formal/Stats/SPPebblingSliding.lean` (imports only `TransformerPebbling.Game`; not yet imported by `Formal.lean`, which this work did not edit). `SlideInv` is the simulation invariant, `slideInv_of_reach` converts a run without sliding of peak `≤ k` (`1 ≤ k`) into the invariant (a sliding run of peak `≤ k - 1` for configurations below `k`; a pending last placement at size `k`), `feasible_slide_of_nosl : 1 ≤ k → (G.pred G.sink).Nonempty → Feasible G false k → Feasible G true (k - 1)`, and
`pebblingNumber_nosl_eq_sl_add_one : (G.pred G.sink).Nonempty → (∃ k, Feasible G false k) → pebblingNumber G false = pebblingNumber G true + 1`. No acyclicity or single-sink hypothesis is needed. `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`. The module is added to the `Formal.Stats` build graph by the coordinator (`lake build Formal.Stats.SPPebblingSliding` succeeds).

## Modelling assumptions taken as hypotheses

- The DAG hypotheses are those of the sibling `series_sandwich`: finitely many vertices, predecessors inside the vertex set, acyclicity by a rank function, every vertex the sink or an ancestor of it; `m` a cut vertex in the sense of the sibling Setting.
- The threshold game's rule "`m` may be placed only if `|C| + c ≤ k`" is part of the definition `TReach`; in the Python implementation `solved.sp_pebbling.threshold_pebbling_number` it is the same rule. The tests compare the Python threshold game with exhaustive search, which is evidence that the definition is the intended one, not a proof of correspondence.

## Not formalized

- The block algorithm (Result 2) and its complexity statement; Corollary 2 (the sandwich as a consequence).
- Everything in the Verification and Exploratory sections of PROOF.md (finite computations, the retention bounds and their failures, the census).
