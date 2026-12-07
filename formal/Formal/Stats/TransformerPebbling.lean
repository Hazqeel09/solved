import Formal.Stats.TransformerPebbling.Game
import Formal.Stats.TransformerPebbling.Restrict
import Formal.Stats.TransformerPebbling.Series
import Formal.Stats.TransformerPebbling.Transformer
import Formal.Stats.TransformerPebbling.Schedule
import Formal.Stats.TransformerPebbling.Result4
import Formal.Stats.TransformerPebbling.OneShot
import Formal.Stats.TransformerPebbling.OneShotLower
import Formal.Stats.TransformerPebbling.Sim
import Formal.Stats.TransformerPebbling.SimTransformer
import Formal.Stats.TransformerPebbling.OneShotUpper
import Formal.Stats.TransformerPebbling.Residual
import Formal.Stats.TransformerPebbling.Decomp
import Formal.Stats.TransformerPebbling.Decomp2
import Formal.Stats.TransformerPebbling.Decomp3
import Formal.Stats.TransformerPebbling.Cut
import Formal.Stats.TransformerPebbling.Strict
import Formal.Stats.TransformerPebbling.Census
import Formal.Stats.TransformerPebbling.CensusDistinct

/-!
# Series decomposition of black pebbling and the pebbling number of stacked transformer DAGs

Kernel-checked Lean 4 / Mathlib formalization of the entry `transformer-dag-pebbling`
(`results/transformer-dag-pebbling/PROOF.md`), Results 1 to 4 and their lemmas, for all `L, H`.

* Game: `Formal.Stats.TransformerPebbling.Dag` (`Step`, `Reach`, `Feasible`, `pebblingNumber`,
  `FeasiblePin`, `pinnedNumber`) and the one-shot model (`OneShotFeasible`, `oneShotNumber`).
* Result 1: `Dag.series_sandwich` (with Lemma A / A' as `Dag.Reach.restrict`, `Dag.restr1`,
  `Dag.restr2`, `Dag.sandwich_lower`, `Dag.sandwich_upper`).
* Result 2: `Dag.oneshot_decomposition` and `Dag.oneshot_decomposition_number`.
* Result 3: `Dag.oneshot_ge_recompute`, `residual_pebbling`, `residual_oneshot`.
* Strictness of Result 1: `strict_upper_T11`, `strict_lower_T21` (with `transformer_isCut`, `transformer_singleSink`).
* Result 4: `transformer_pebbling_slide`, `transformer_pebbling_noslide`,
  `oneshot_transformer_slide`, `oneshot_transformer_noslide` and the comparison theorems below.

The board game and several proof techniques follow `Arah.Pebbling` (read only, trees); the DAG
sandwich and the one-shot decomposition were reproved here for the manuscript's definitions.
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

/-- Result 4, one-shot model with sliding: `π_s(T(L,H)) = H + 3` for every `L, H ≥ 1`. -/
theorem oneshot_transformer_slide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    IsLeast {k | OneShotFeasible (transformerDag L H) true (fun _ => 1) k} (H + 3) :=
  ⟨(oneshot_transformer_upper hL hH).1, fun _ hk => (oneshot_transformer_lower hL hH hk).1⟩

/-- Result 4, one-shot model without sliding: `π(T(L,H)) = H + 4` for every `L, H ≥ 1`. -/
theorem oneshot_transformer_noslide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    IsLeast {k | OneShotFeasible (transformerDag L H) false (fun _ => 1) k} (H + 4) :=
  ⟨(oneshot_transformer_upper hL hH).2, fun _ hk => (oneshot_transformer_lower hL hH hk).2 rfl⟩

/-- `π_s(T(L,H)) = H + 3` as a value. -/
theorem oneShotNumber_transformer_slide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    oneShotNumber (transformerDag L H) true (fun _ => 1) = H + 3 :=
  (oneshot_transformer_slide L H hL hH).csInf_eq

/-- `π(T(L,H)) = H + 4` as a value. -/
theorem oneShotNumber_transformer_noslide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    oneShotNumber (transformerDag L H) false (fun _ => 1) = H + 4 :=
  (oneshot_transformer_noslide L H hL hH).csInf_eq

/-- Result 4, comparison: for `L = 1` the one-shot optimum exceeds the recompute number by one
(both conventions); for `L ≥ 2` they agree (both conventions). -/
theorem oneshot_vs_recompute (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) (sl : Bool) :
    (L = 1 → oneShotNumber (transformerDag L H) sl (fun _ => 1) =
        pebblingNumber (transformerDag L H) sl + 1) ∧
      (2 ≤ L → oneShotNumber (transformerDag L H) sl (fun _ => 1) =
        pebblingNumber (transformerDag L H) sl) := by
  have hs := pebblingNumber_transformer_slide L H hL hH
  have hn := pebblingNumber_transformer_noslide L H hL hH
  rw [hs] at hn
  cases sl
  · rw [oneShotNumber_transformer_noslide L H hL hH, hn]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; simp
    · simp [show L ≠ 1 by omega]
  · rw [oneShotNumber_transformer_slide L H hL hH, hs]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; simp
    · simp [show L ≠ 1 by omega]

end Formal.Stats.TransformerPebbling
