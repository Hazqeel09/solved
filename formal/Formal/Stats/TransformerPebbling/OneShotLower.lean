import Formal.Stats.TransformerPebbling.OneShot
import Formal.Stats.TransformerPebbling.Transformer

/-!
# Result 4, one-shot lower bound: `π_s(T(L,H)) ≥ H + 3` and `π(T(L,H)) ≥ H + 4`
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

open scoped Classical

/-- At the step that computes the last head `a_j` of block `0`, `H + 3` vertices are live. -/
theorem live_card_ge {L H j : ℕ} (hL : 1 ≤ L) (hj : j < H) {D : Finset TV}
    (hcl : ∀ x ∈ D, (transformerDag L H).pred x ⊆ D) (hn : aa 0 j ∉ D)
    (hp : (transformerDag L H).pred (aa 0 j) ⊆ D) (hall : ∀ i, i < H → i ≠ j → aa 0 i ∈ D) :
    H + 3 ≤ (liveSet (transformerDag L H) D).card := by
  have hL' : 0 < L := hL
  have hq : qq 0 j ∈ D := hp (by simp [tv_pred, tpred])
  have hk : kk 0 j ∈ D := hp (by simp [tv_pred, tpred])
  have hv : vv 0 j ∈ D := hp (by simp [tv_pred, tpred])
  have hln : ln 0 ∈ D := hcl _ hq (by simp [tv_pred, tpred])
  have hx : inp 0 ∈ D := hcl _ hln (by simp [tv_pred, tpred])
  have hoo : oo 0 ∉ D := fun h => hn (hcl _ h (by
    show aa 0 j ∈ tpred H (oo 0)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  have hyy : yy 0 ∉ D := fun h => hoo (hcl _ h (by simp [tv_pred, tpred]))
  have hsub : insert (inp 0) (headSet H 0 j) ⊆ liveSet (transformerDag L H) D := by
    intro x hxm
    simp only [headSet, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_range] at hxm
    simp only [liveSet, Finset.mem_filter]
    rcases hxm with rfl | rfl | rfl | rfl | ⟨i, ⟨hij, hi⟩, rfl⟩
    · exact ⟨hx, Or.inr ⟨yy 0, by simp [tv_verts, InV, hL'], by simp [tv_pred, tpred], hyy⟩⟩
    · exact ⟨hq, Or.inr ⟨aa 0 j, by simp [tv_verts, InV, hL', hj], by simp [tv_pred, tpred], hn⟩⟩
    · exact ⟨hk, Or.inr ⟨aa 0 j, by simp [tv_verts, InV, hL', hj], by simp [tv_pred, tpred], hn⟩⟩
    · exact ⟨hv, Or.inr ⟨aa 0 j, by simp [tv_verts, InV, hL', hj], by simp [tv_pred, tpred], hn⟩⟩
    · exact ⟨hall i hi hij, Or.inr ⟨oo 0, by simp [tv_verts, InV, hL'], by
        show aa 0 i ∈ tpred H (oo 0)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, hoo⟩⟩
  have hcard : (insert (inp 0) (headSet H 0 j)).card = H + 3 := by
    rw [Finset.card_insert_of_notMem, card_headSet hj]
    simp [headSet]
  calc H + 3 = (insert (inp 0) (headSet H 0 j)).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

theorem oneshot_lower_core {L H : ℕ} (hL : 1 ≤ L) (_hH : 1 ≤ H) {sl : Bool} {k : ℕ} :
    ∀ (σ : List TV) (D : Finset TV),
      (∀ x ∈ D, (transformerDag L H).pred x ⊆ D) →
      ¬ ((Finset.range H).image (aa 0) ⊆ D) →
      (Finset.range H).image (aa 0) ⊆ D ∪ σ.toFinset →
      OrderOK (transformerDag L H) sl (fun _ => 1) k D σ →
      H + 3 ≤ k ∧ (sl = false → H + 4 ≤ k) := by
  intro σ
  induction σ with
  | nil =>
    intro D _ hA hsub _
    exact absurd (by simpa using hsub) hA
  | cons v σ ih =>
    intro D hcl hA hsub hok
    obtain ⟨hv, hnD, hp, hc, hrest⟩ := hok
    have hcl' : ∀ x ∈ insert v D, (transformerDag L H).pred x ⊆ insert v D := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp.trans (Finset.subset_insert _ _)
      · exact (hcl x hx).trans (Finset.subset_insert _ _)
    by_cases hA' : (Finset.range H).image (aa 0) ⊆ insert v D
    · -- `v` is the last head
      have hvA : v ∈ (Finset.range H).image (aa 0) := by
        by_contra hvA
        apply hA
        intro x hx
        rcases Finset.mem_insert.mp (hA' hx) with rfl | h
        · exact absurd hx hvA
        · exact h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvA
      have hj' : j < H := Finset.mem_range.mp hj
      have hall : ∀ i, i < H → i ≠ j → aa 0 i ∈ D := by
        intro i hi hij
        rcases Finset.mem_insert.mp (hA' (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
          with h | h
        · exact absurd (aa_inj 0 h) hij
        · exact h
      have hlive := live_card_ge hL hj' hcl hnD hp hall
      unfold stepCost at hc
      have hsum : ∑ u ∈ liveSet (transformerDag L H) D, (1 : ℕ) =
          (liveSet (transformerDag L H) D).card := by simp
      cases sl
      · simp only [Bool.false_eq_true, ↓reduceIte, hsum] at hc
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [↓reduceIte, hsum] at hc
        exact ⟨by omega, fun h => by simp at h⟩
    · refine ih (insert v D) hcl' hA' ?_ hrest
      intro x hx
      have := hsub hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
      tauto

/-- Result 4 (one-shot lower bound): any order of `T(L, H)` has a step of cost at least `H + 3`
(sliding) or `H + 4` (no sliding), for every `L ≥ 1`, `H ≥ 1`. -/
theorem oneshot_transformer_lower {L H : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H) {sl : Bool} {k : ℕ}
    (h : OneShotFeasible (transformerDag L H) sl (fun _ => 1) k) :
    H + 3 ≤ k ∧ (sl = false → H + 4 ≤ k) := by
  obtain ⟨σ, hσ, hok⟩ := h
  refine oneshot_lower_core hL hH σ ∅ (by simp) ?_ ?_ hok
  · intro h
    have : aa 0 0 ∈ (∅ : Finset TV) := h (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hH, rfl⟩)
    simp at this
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.empty_union, List.mem_toFinset]
    exact (hσ _).mpr (by have hL' : 0 < L := hL; simp [tv_verts, InV, hL', Finset.mem_range.mp hj])

end Formal.Stats.TransformerPebbling
