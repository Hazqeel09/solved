import Formal.Stats.TransformerPebbling.Series

/-!
# The one-shot (no recomputation) model, `π ≥ p`, and a simulation principle for upper bounds

Model (manuscript, Setting). A one-shot schedule is a topological order of the vertices with
non-negative integer weights `w`. After computing a set `D`, the live vertices are those in `D`
that are the sink or have a successor outside `D`. Computing `v` at live weight `L` costs
`L + w v` (no sliding) or `max (L) (L - f + w v)` (sliding), where `f` is the weight of the
predecessors of `v` whose successors all lie in `D ∪ {v}` and that are not the sink.
-/

namespace Formal.Stats.TransformerPebbling

open Dag

variable {V : Type*} [DecidableEq V]

namespace Dag

open scoped Classical

open scoped Classical in
/-- Live vertices after computing `D`. -/
noncomputable def liveSet (G : Dag V) (D : Finset V) : Finset V :=
  D.filter (fun u => u = G.sink ∨ ∃ z ∈ G.verts, u ∈ G.pred z ∧ z ∉ D)

open scoped Classical in
/-- Predecessors of `v` freed when `v` is computed after `D`. -/
noncomputable def freedSet (G : Dag V) (D : Finset V) (v : V) : Finset V :=
  (G.pred v).filter (fun u => u ≠ G.sink ∧ ∀ z ∈ G.verts, u ∈ G.pred z → z ∈ insert v D)

/-- The step cost of computing `v` after `D`. -/
noncomputable def stepCost (G : Dag V) (sl : Bool) (w : V → ℕ) (D : Finset V) (v : V) : ℕ :=
  if sl then max (∑ u ∈ liveSet G D, w u)
      (∑ u ∈ liveSet G D, w u - ∑ u ∈ freedSet G D v, w u + w v)
  else ∑ u ∈ liveSet G D, w u + w v

/-- `OrderOK G sl w k D σ`: `σ` is a topological order continuing from the computed set `D` in
which every step costs at most `k`. -/
def OrderOK (G : Dag V) (sl : Bool) (w : V → ℕ) (k : ℕ) : Finset V → List V → Prop
  | _, [] => True
  | D, v :: σ => v ∈ G.verts ∧ v ∉ D ∧ G.pred v ⊆ D ∧ stepCost G sl w D v ≤ k ∧
      OrderOK G sl w k (insert v D) σ

/-- A topological order of all vertices with max step cost `≤ k`. -/
def OneShotFeasible (G : Dag V) (sl : Bool) (w : V → ℕ) (k : ℕ) : Prop :=
  ∃ σ : List V, (∀ v, v ∈ σ ↔ v ∈ G.verts) ∧ OrderOK G sl w k ∅ σ

/-- The same with the source `m` computed first (`π(G; w; pin m)`). -/
def OneShotFeasiblePin (G : Dag V) (sl : Bool) (w : V → ℕ) (m : V) (k : ℕ) : Prop :=
  ∃ σ : List V, (∀ v, v ∈ m :: σ ↔ v ∈ G.verts) ∧ OrderOK G sl w k ∅ (m :: σ)

/-- `π(G; w)` (`π_s` when `sl = true`). -/
noncomputable def oneShotNumber (G : Dag V) (sl : Bool) (w : V → ℕ) : ℕ :=
  sInf {k | OneShotFeasible G sl w k}

/-- `π(G; w; pin m)`. -/
noncomputable def oneShotPinned (G : Dag V) (sl : Bool) (w : V → ℕ) (m : V) : ℕ :=
  sInf {k | OneShotFeasiblePin G sl w m k}

theorem OrderOK_append {G : Dag V} {sl : Bool} {w : V → ℕ} {k : ℕ} :
    ∀ (D : Finset V) (σ τ : List V),
      OrderOK G sl w k D (σ ++ τ) ↔
        OrderOK G sl w k D σ ∧ OrderOK G sl w k (D ∪ σ.toFinset) τ := by
  intro D σ
  induction σ generalizing D with
  | nil => intro τ; simp [OrderOK]
  | cons v σ ih =>
    intro τ
    have e : insert v D ∪ σ.toFinset = D ∪ (v :: σ).toFinset := by
      ext x; simp [or_left_comm]
    simp only [List.cons_append, OrderOK, ih, e, and_assoc]

theorem liveSet_subset {G : Dag V} (D : Finset V) : liveSet G D ⊆ D := fun _ h =>
  (Finset.mem_filter.mp h).1

theorem liveSet_insert_subset {G : Dag V} (D : Finset V) (v : V) :
    liveSet G (insert v D) ⊆ insert v (liveSet G D) := by
  intro x hx
  simp only [liveSet, Finset.mem_filter, Finset.mem_insert] at hx ⊢
  obtain ⟨hxD, hx2⟩ := hx
  rcases hxD with rfl | hxD
  · exact Or.inl rfl
  · refine Or.inr ⟨hxD, ?_⟩
    rcases hx2 with h | ⟨z, hz, hxz, hzD⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, hxz, fun h => hzD (Or.inr h)⟩

theorem pred_sub_live {G : Dag V} {D : Finset V} {v : V} (hv : v ∈ G.verts) (hn : v ∉ D)
    (hp : G.pred v ⊆ D) : G.pred v ⊆ liveSet G D := by
  intro u hu
  simp only [liveSet, Finset.mem_filter]
  exact ⟨hp hu, Or.inr ⟨v, hv, hu, hn⟩⟩

/-- Result 3, first half: `π ≥ p` and `π_s ≥ p_s` (unit weights). An order with step costs at
most `k` yields a run of peak at most `k` that pebbles the sink. -/
theorem oneshot_ge_recompute {G : Dag V} {sl : Bool} {k : ℕ} (hs : G.sink ∈ G.verts)
    (h : OneShotFeasible G sl (fun _ => 1) k) : Feasible G sl k := by
  obtain ⟨σ, hσ, hok⟩ := h
  have key : ∀ (σ : List V) (D : Finset V),
      Reach G sl ∅ (fun X : Finset V => X.card ≤ k) ∅ (liveSet G D) →
      OrderOK G sl (fun _ => 1) k D σ →
      Reach G sl ∅ (fun X : Finset V => X.card ≤ k) ∅ (liveSet G (D ∪ σ.toFinset)) := by
    intro σ
    induction σ with
    | nil => intro D h _; simpa using h
    | cons v σ ih =>
      intro D hD hok
      obtain ⟨hv, hnD, hp, hc, hrest⟩ := hok
      have e : insert v D ∪ σ.toFinset = D ∪ (v :: σ).toFinset := by
        ext x; simp [or_left_comm]
      rw [← e]
      refine ih _ ?_ hrest
      -- one step from `liveSet D` to `liveSet (insert v D)`
      have hC := hD.start_P.2
      have hL : (liveSet G D).card ≤ k := hC
      have hpl := pred_sub_live hv hnD hp
      have hvn : v ∉ liveSet G D := fun h => hnD (liveSet_subset D h)
      have hsum : ∑ u ∈ liveSet G D, (1 : ℕ) = (liveSet G D).card := by simp
      -- place `v` or slide a freed predecessor onto it
      have hfin : ∃ R : Finset V, Reach G sl ∅ (fun X : Finset V => X.card ≤ k) ∅ R ∧
          insert v (liveSet G D) ⊇ R ∧ liveSet G (insert v D) ⊆ R := by
        by_cases hfr : sl = true ∧ (freedSet G D v).Nonempty
        · obtain ⟨hsl, u, hu⟩ := hfr
          have hu' := Finset.mem_filter.mp hu
          have huL : u ∈ liveSet G D := hpl hu'.1
          have hnew := hD.slide hsl hv hvn hu'.1 hpl (Finset.notMem_empty u)
            (le_trans (card_slide_le v huL) hL)
          refine ⟨_, hnew, ?_, ?_⟩
          · intro x hx
            exact Finset.mem_insert.mpr
              (Finset.mem_insert.mp hx |>.imp id fun h => Finset.mem_of_mem_erase h)
          · intro x hx
            have hx1 := liveSet_insert_subset D v hx
            rcases Finset.mem_insert.mp hx1 with rfl | hxl
            · exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hxl⟩)
              rintro rfl
              simp only [liveSet, Finset.mem_filter] at hx
              rcases hx.2 with h | ⟨z, hz, hxz, hzD⟩
              · exact hu'.2.1 h
              · exact hzD (hu'.2.2 z hz hxz)
        · have hf0 : sl = true → (freedSet G D v) = ∅ := by
            intro hsl
            by_contra hne
            exact hfr ⟨hsl, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have hcost : (liveSet G D).card + 1 ≤ k := by
            unfold stepCost at hc
            cases sl
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc
              simpa using hc
            · have := hf0 rfl
              simp only [↓reduceIte, this, Finset.sum_empty, Nat.sub_zero] at hc
              simp at hc
              omega
          have hnew := hD.place hv hvn hpl (le_trans (card_ins v _) hcost)
          refine ⟨_, hnew, Finset.Subset.refl _, liveSet_insert_subset D v⟩
      obtain ⟨R, hR, hR1, hR2⟩ := hfin
      have := hR.remove_sub (fun X Y hYX hX => le_trans (Finset.card_le_card hYX) hX)
        (R \ liveSet G (insert v D))
        Finset.sdiff_subset (fun u _ => Finset.notMem_empty u)
      rwa [Finset.sdiff_sdiff_eq_self hR2] at this
  have r0 : Reach G sl ∅ (fun X : Finset V => X.card ≤ k) ∅ (liveSet G ∅) := by
    have e : liveSet G (∅ : Finset V) = ∅ := by simp [liveSet]
    rw [e]; exact Reach.refl _ (by simp)
  have := key σ ∅ r0 hok
  refine ⟨_, ?_, this⟩
  simp only [liveSet, Finset.mem_filter, Finset.empty_union, List.mem_toFinset]
  exact ⟨(hσ _).mpr hs, Or.inl trivial⟩

end Dag

end Formal.Stats.TransformerPebbling
