# Formalization — `tape-dag-pebble-memory-barriers`

Module: [TapePebble.lean](../../formal/Formal/Geometry/TapePebble.lean). Namespace: `Formal.Geometry.TapePebble` (tree material in `Formal.Geometry.TapePebble.BTree`). Toolchain: Lean 4.34.1, Mathlib (as pinned in `lake-manifest.json`). Imports only Mathlib.

Definitions (all in `BTree`): `BTree` (inductive: `leaf`, `node l r`); `label` (Ershov/Strahler number); `Cfg T` (configurations, a Boolean per node, defined by recursion on `T`); `size`, `root`, `empty`, `single`, `dropRoot`; `Step T C C'` (one move of the black pebble game with sliding, including "stay"); `IsRun T n s` (a sequence `s : N -> Cfg T` with `s 0 = empty T` and `Step T (s i) (s (i + 1))` for `i < n`); `ReachB T ok C D` (reflexive-transitive closure of `Step` with every new configuration satisfying `ok`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 (upper bound) | `Formal.Geometry.TapePebble.BTree.reach_single` | For every `T`: `ReachB T (fun c => size T c <= label T) (empty T) (single T)`. |
| 1 | `Formal.Geometry.TapePebble.BTree.reachB_run` | Converts `ReachB T ok (empty T) D` with `ok (empty T)` into `exists n s, IsRun T n s and s n = D and forall i <= n, ok (s i)`. |
| 2 (lower bound) | `Formal.Geometry.TapePebble.BTree.peak_lower` | For every `T`, `n`, `s` with `IsRun T n s` and `root T (s n) = true`: `exists i <= n, label T <= size T (s i)`. |
| 1 and 2 | `Formal.Geometry.TapePebble.BTree.pebble_number_eq_label` | For every `T`: (exists a run with `root = true` at the end and `size <= label T` throughout) and (for every run with `root = true` at the end and `size <= k` throughout, `label T <= k`). |
| 3 | `Formal.Geometry.TapePebble.BTree.label_complete` | `label (complete h) = h + 1`. |
| 3 | `Formal.Geometry.TapePebble.BTree.complete_tree_pebble_number` | The two components of `pebble_number_eq_label` for `complete h` with `label` replaced by `h + 1`. |
| 3 | `Formal.Geometry.TapePebble.BTree.label_comb` | `label (comb (k + 1)) = 2`. |
| 3 | `Formal.Geometry.TapePebble.BTree.comb_pebble_number` | The two components of `pebble_number_eq_label` for `comb (k + 1)` with `label` replaced by `2`. |
| 4 | `Formal.Geometry.TapePebble.cut_live_mem_floor` | For a finite set `S`, `w : iota -> R`, with `wmin <= w i` on `S` and `sum_{i in S} w i <= Mpeak`: `|S| * wmin <= Mpeak`. |
| 5 | `Formal.Geometry.TapePebble.splice_congruence` | Function composition is associative at `x`; `g' (f x) = g (f x)` implies `h (g' (f x)) = h (g (f x))`; real addition is associative. (Renamed from `cut_glue_invariance`.) |
| 6 | `Formal.Geometry.TapePebble.checkpoint_cost_amgm` | For `0 < T`, `0 < M`: `2 sqrt T <= M + T / M`; `sqrt T + T / sqrt T = 2 sqrt T`; `M != sqrt T -> 2 sqrt T < M + T / M`. (Renamed from `griewank_sqrt_trade`.) |
| 7 | `Formal.Geometry.TapePebble.copy_discard_slots` | For integers: `(L0 + nAlloc + nCopy - nDisc <= L0 <-> nAlloc + nCopy <= nDisc)` and `nCopy = 0 -> L0 + nAlloc + nCopy - nDisc = L0 + nAlloc - nDisc`. |

Supporting lemmas that are also proved: `label_pos`, `step_refl`, `step_dropRoot`, `step_left`, `step_right`, `run_left`, `run_right`, `combine_peaks`, `reachB_left`, `reachB_right`, `eq_empty_of_size_zero`, size lemmas.

Removed: `strahler_binary_tree` (it was a recursion `s 0 = 1`, `s (h + 1) = max s s + 1` defined on the height only, so `s h = h + 1` held by definition; replaced by Results 1-3 on arbitrary trees).

## Modelling assumptions taken as hypotheses

* The pebble game (`Step`) is the model of register allocation; it is a definition. The theorem is a statement about this game, not about any compiler.

## Not formalized

* Griewank's binomial checkpointing (`binomial(s + t, s)`), and any claim about reversal of tapes or automatic differentiation.
* Pebbling of DAGs with sharing; models without sliding; the memory-operand variant of Sethi-Ullman.
* Cost models with unequal register sizes.

## Trust

Kernel checking by Lean. The axiom audit of every theorem listed in the catalogue is generated in `formal/FormalTests/Axioms.lean` and checked with `python -m scripts.check_formalization`; only `propext`, `Classical.choice` and `Quot.sound` are permitted.
