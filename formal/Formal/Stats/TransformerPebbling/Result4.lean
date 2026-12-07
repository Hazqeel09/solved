import Formal.Stats.TransformerPebbling.Schedule

/-!
# Result 4 (recompute part): the pebbling number of stacked transformer DAGs
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

/-- Result 4, sliding game: for all `L, H ≥ 1`, the least peak of a run of the black pebble
game with sliding (recomputation allowed) that pebbles the sink of `T(L, H)` is `H + 2` if
`L = 1` and `H + 3` if `L ≥ 2`. -/
theorem transformer_pebbling_slide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    IsLeast {k | Feasible (transformerDag L H) true k} (if L = 1 then H + 2 else H + 3) := by
  by_cases h1 : L = 1
  · subst h1
    refine ⟨by simpa using feasible_slide_one hH, fun k hk => ?_⟩
    obtain ⟨D, hD, hr⟩ := hk
    simpa using (lb_one hH le_rfl hr hD).1
  · refine ⟨by simpa [h1] using feasible_slide_succ hL hH, fun k hk => ?_⟩
    obtain ⟨D, hD, hr⟩ := hk
    simpa [h1] using (lb_two hH (by omega) hr hD).1

/-- Result 4, no sliding: `p(T(L,H)) = p_s(T(L,H)) + 1`, i.e. `H + 3` for `L = 1` and `H + 4`
for `L ≥ 2`. -/
theorem transformer_pebbling_noslide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    IsLeast {k | Feasible (transformerDag L H) false k}
      ((if L = 1 then H + 2 else H + 3) + 1) := by
  by_cases h1 : L = 1
  · subst h1
    refine ⟨by simpa using (feasible_slide_one hH).sl_to_nosl, fun k hk => ?_⟩
    obtain ⟨D, hD, hr⟩ := hk
    have := (lb_one hH le_rfl hr hD).2 rfl
    simp; omega
  · refine ⟨by simpa [h1] using (feasible_slide_succ hL hH).sl_to_nosl, fun k hk => ?_⟩
    obtain ⟨D, hD, hr⟩ := hk
    have := (lb_two hH (by omega) hr hD).2 rfl
    simp [h1]; omega

/-- The pebbling numbers as values: `p_s(T(L,H))`. -/
theorem pebblingNumber_transformer_slide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    pebblingNumber (transformerDag L H) true = if L = 1 then H + 2 else H + 3 :=
  (transformer_pebbling_slide L H hL hH).csInf_eq

/-- `p(T(L,H)) = p_s(T(L,H)) + 1`. -/
theorem pebblingNumber_transformer_noslide (L H : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    pebblingNumber (transformerDag L H) false =
      pebblingNumber (transformerDag L H) true + 1 := by
  rw [pebblingNumber_transformer_slide L H hL hH]
  exact (transformer_pebbling_noslide L H hL hH).csInf_eq

end Formal.Stats.TransformerPebbling
