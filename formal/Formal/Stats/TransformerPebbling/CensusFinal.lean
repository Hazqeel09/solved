import Formal.Stats.TransformerPebbling.CensusChecks

/-!
# Result 5: the census values (assembled)

States the exact values, from `census_ok` (assembled in the generated `CensusChecks` from the piece checks `CensusCheck1 …`).
-/

namespace Formal.Stats.TransformerPebbling.Census

open Dag CensusData

/-- Result 5, exact values: for each listed DAG, its recompute and one-shot numbers in both conventions. -/
theorem census_numbers : ∀ r ∈ census,
    pebblingNumber (cdag r.n r.pre) true = r.sl.p ∧
      oneShotNumber (cdag r.n r.pre) true (fun _ => 1) = r.sl.pi ∧
      pebblingNumber (cdag r.n r.pre) false = r.nosl.p ∧
      oneShotNumber (cdag r.n r.pre) false (fun _ => 1) = r.nosl.pi :=
  fun r hr => recOK_sound (List.all_eq_true.1 census_ok r hr)

/-- The census has 1397 entries. -/
theorem census_length : census.length = 1397 := by decide +kernel

/-- In the sliding game 278 classes have `p_s < π_s`, and none has `π_s < p_s`. -/
theorem census_gain_slide :
    (census.filter (fun r => decide (r.sl.p < r.sl.pi))).length = 278 ∧
      census.all (fun r => decide (r.sl.p ≤ r.sl.pi)) = true := by decide +kernel

/-- Without sliding the same: 278 classes have `p < π`, and none has `π < p`. -/
theorem census_gain_noslide :
    (census.filter (fun r => decide (r.nosl.p < r.nosl.pi))).length = 278 ∧
      census.all (fun r => decide (r.nosl.p ≤ r.nosl.pi)) = true := by decide +kernel

/-- Recomputation strictly beats every one-shot order on the listed DAG, in the sliding game. -/
theorem census_gain_semantic {r : Rec} (hr : r ∈ census) (h : r.sl.p < r.sl.pi) :
    pebblingNumber (cdag r.n r.pre) true <
      oneShotNumber (cdag r.n r.pre) true (fun _ => 1) := by
  obtain ⟨a, b, -, -⟩ := census_numbers r hr
  rw [a, b]; exact h

end Formal.Stats.TransformerPebbling.Census
