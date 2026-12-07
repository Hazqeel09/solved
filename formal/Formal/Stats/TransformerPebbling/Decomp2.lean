import Formal.Stats.TransformerPebbling.Decomp

/-!
# Result 2: `π(G; w) = max (π(G1; w), π(G2; w; pin m))` at a cut vertex
-/

namespace Formal.Stats.TransformerPebbling

open Dag

variable {V : Type*} [DecidableEq V]

namespace Dag

open scoped Classical

section order

theorem OrderOK.notin {G : Dag V} {sl : Bool} {w : V → ℕ} {k : ℕ} :
    ∀ (σ : List V) (D : Finset V), OrderOK G sl w k D σ → ∀ v ∈ σ, v ∉ D ∧ v ∈ G.verts := by
  intro σ
  induction σ with
  | nil => intro D _ v hv; simp at hv
  | cons a σ ih =>
    intro D hok v hv
    obtain ⟨ha, hnD, hp, hc, hrest⟩ := hok
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hnD, ha⟩
    · have := ih _ hrest v hv
      exact ⟨fun h => this.1 (Finset.mem_insert_of_mem h), this.2⟩

theorem OrderOK.closed {G : Dag V} {sl : Bool} {w : V → ℕ} {k : ℕ} :
    ∀ (σ : List V) (D : Finset V), OrderOK G sl w k D σ → (∀ x ∈ D, G.pred x ⊆ D) →
      ∀ x ∈ D ∪ σ.toFinset, G.pred x ⊆ D ∪ σ.toFinset := by
  intro σ
  induction σ with
  | nil => intro D _ hD x hx; simpa using hD x (by simpa using hx)
  | cons a σ ih =>
    intro D hok hD
    obtain ⟨ha, hnD, hp, hc, hrest⟩ := hok
    have hD' : ∀ x ∈ insert a D, G.pred x ⊆ insert a D := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp.trans (Finset.subset_insert _ _)
      · exact (hD x hx).trans (Finset.subset_insert _ _)
    have := ih _ hrest hD'
    have e : insert a D ∪ σ.toFinset = D ∪ (a :: σ).toFinset := by
      ext x; simp [or_left_comm]
    rwa [e] at this

theorem anc_closed {G : Dag V} {D : Finset V} (hD : ∀ x ∈ D, G.pred x ⊆ D) {u x : V}
    (h : Relation.TransGen G.R u x) (hx : x ∈ D) : u ∈ D := by
  induction h with
  | single hab => exact hD _ hx hab
  | tail _ hbc ih => exact ih (hD _ hx hbc)

theorem stepCost_ge {G : Dag V} (sl : Bool) (w : V → ℕ) (D : Finset V) (v : V) :
    w v ≤ stepCost G sl w D v := by
  unfold stepCost
  cases sl <;> simp <;> omega

end order

section decomp

variable {G : Dag V} {m : V}

theorem stepCost_below (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {D : Finset V}
    (hD : ∀ x ∈ D, x ∈ (G1 G m).verts ∧ x ≠ m) {v : V} (hv : v ∈ (G1 G m).verts)
    (sl : Bool) (w : V → ℕ) : stepCost G sl w D v = stepCost (G1 G m) sl w D v := by
  unfold stepCost
  rw [live_below hW hc hs hms hD, freed_below hW hc hs hms hv]

theorem stepCost_above (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {D D2 : Finset V}
    (hD : ∀ x, x ∈ D ↔ (x ∈ (G1 G m).verts ∨ x ∈ D2))
    (hD2 : ∀ x ∈ D2, x ∈ (G2 G m).verts ∧ x ≠ m) {v : V} (hv : v ∈ (G2 G m).verts)
    (hvm : v ≠ m) (sl : Bool) (w : V → ℕ) :
    stepCost G sl w D v = stepCost (G2 G m) sl w (insert m D2) v := by
  unfold stepCost
  rw [live_above hW hc hs hms hD hD2, freed_above hW hc hD hv hvm]

theorem stepCost_first (sl : Bool) (w : V → ℕ) :
    stepCost (G2 G m) sl w ∅ m = w m := by
  have h1 : liveSet (G2 G m) (∅ : Finset V) = ∅ := by simp [liveSet]
  have h2 : freedSet (G2 G m) (∅ : Finset V) m = ∅ := by simp [freedSet, G2_pred_m]
  unfold stepCost
  rw [h1, h2]
  cases sl <;> simp

theorem congr_below (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {sl : Bool} {w : V → ℕ} {k : ℕ} :
    ∀ (σ : List V) (D : Finset V), (∀ x ∈ D, x ∈ (G1 G m).verts ∧ x ≠ m) →
      (∀ v ∈ σ, v ∈ (G1 G m).verts ∧ v ≠ m) →
      (OrderOK G sl w k D σ ↔ OrderOK (G1 G m) sl w k D σ) := by
  intro σ
  induction σ with
  | nil => intro _ _ _; simp [OrderOK]
  | cons v σ ih =>
    intro D hD hσ
    have hv := hσ v (List.mem_cons_self ..)
    have hD' : ∀ x ∈ insert v D, x ∈ (G1 G m).verts ∧ x ≠ m := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact hD x hx
    have := ih (insert v D) hD' (fun x hx => hσ x (List.mem_cons_of_mem _ hx))
    simp only [OrderOK, this, stepCost_below hW hc hs hms hD hv.1]
    constructor
    · rintro ⟨_, a, b, c, d⟩; exact ⟨hv.1, a, b, c, d⟩
    · rintro ⟨_, a, b, c, d⟩; exact ⟨hv.1.1, a, b, c, d⟩

theorem congr_above (hW : Wf G) (hc : IsCut G m) (hs : G.sink ∈ G.verts)
    (hms : Relation.TransGen G.R m G.sink) {sl : Bool} {w : V → ℕ} {k : ℕ} :
    ∀ (σ : List V) (D D2 : Finset V), (∀ x, x ∈ D ↔ (x ∈ (G1 G m).verts ∨ x ∈ D2)) →
      (∀ x ∈ D2, x ∈ (G2 G m).verts ∧ x ≠ m) →
      (∀ v ∈ σ, v ∈ (G2 G m).verts ∧ v ≠ m) →
      (OrderOK G sl w k D σ ↔ OrderOK (G2 G m) sl w k (insert m D2) σ) := by
  intro σ
  induction σ with
  | nil => intro _ _ _ _ _; simp [OrderOK]
  | cons v σ ih =>
    intro D D2 hD hD2 hσ
    have hv := hσ v (List.mem_cons_self ..)
    have hD' : ∀ x, x ∈ insert v D ↔ (x ∈ (G1 G m).verts ∨ x ∈ insert v D2) := by
      intro x
      simp only [Finset.mem_insert, hD]; tauto
    have hD2' : ∀ x ∈ insert v D2, x ∈ (G2 G m).verts ∧ x ≠ m := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact hD2 x hx
    have := ih (insert v D) (insert v D2) hD' hD2' (fun x hx => hσ x (List.mem_cons_of_mem _ hx))
    have e : insert v (insert m D2) = insert m (insert v D2) := Finset.insert_comm _ _ _
    simp only [OrderOK, e, ← this, stepCost_above hW hc hs hms hD hD2 hv.1 hv.2]
    have hv1 : v ∉ (G1 G m).verts := fun h => hv.2 (cut_V1V2 hW h hv.1)
    have hpred : G.pred v ⊆ D ↔ (G2 G m).pred v ⊆ insert m D2 := by
      rw [G2_pred_ne v hv.2]
      constructor
      · intro h u hu
        have hu2 := pred_G2 hW hc hv.1 hv.2 hu
        rcases (hD u).mp (h hu) with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl (cut_V1V2 hW h1 hu2))
        · exact Finset.mem_insert_of_mem h1
      · intro h u hu
        have := h hu
        rcases Finset.mem_insert.mp this with rfl | h1
        · exact (hD _).mpr (Or.inl ⟨hc.m_mem, Or.inl rfl⟩)
        · exact (hD u).mpr (Or.inr h1)
    have hnot : v ∉ D ↔ v ∉ insert m D2 := by
      simp only [hD, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨_, h⟩; exact ⟨hv.2, h⟩
      · rintro ⟨_, h⟩; exact ⟨hv1, h⟩
    constructor
    · rintro ⟨_, a, b, c, d⟩; exact ⟨hv.1, hnot.mp a, hpred.mp b, c, d⟩
    · rintro ⟨_, a, b, c, d⟩; exact ⟨hv.1.1, hnot.mpr a, hpred.mpr b, c, d⟩

end decomp

end Dag

end Formal.Stats.TransformerPebbling
