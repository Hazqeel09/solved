import Formal.Stats.TransformerPebbling.Game

/-!
# Runs as sequences, first-placement facts, and restriction of runs (Lemmas A and A')
-/

namespace Formal.Stats.TransformerPebbling

open Classical

namespace Dag

variable {V : Type*} [DecidableEq V] {G : Dag V} {sl : Bool} {keep : Finset V} {P Q : Finset V → Prop}

/-- A move adds at most one vertex. -/
theorem Step.new_unique {C C' : Finset V} (h : Step G sl keep C C') {x y : V}
    (hx : x ∉ C) (hx' : x ∈ C') (hy : y ∉ C) (hy' : y ∈ C') : x = y := by
  cases h with
  | place v _ _ _ =>
    rcases Finset.mem_insert.mp hx' with rfl | h
    · rcases Finset.mem_insert.mp hy' with rfl | h'
      · rfl
      · exact absurd h' hy
    · exact absurd h hx
  | remove u _ _ => exact absurd (Finset.mem_of_mem_erase hx') hx
  | slide u v _ _ _ _ _ _ =>
    rcases Finset.mem_insert.mp hx' with rfl | h
    · rcases Finset.mem_insert.mp hy' with rfl | h'
      · rfl
      · exact absurd (Finset.mem_of_mem_erase h') hy
    · exact absurd (Finset.mem_of_mem_erase h) hx

/-- A vertex that appears after a move was placed (or slid onto) by that move. -/
theorem Step.put {C C' : Finset V} (h : Step G sl keep C C') {v : V} (hv : v ∉ C) (hv' : v ∈ C') :
    v ∈ G.verts ∧ G.pred v ⊆ C ∧
      (C' = insert v C ∨ (sl = true ∧ ∃ u ∈ G.pred v, u ∉ keep ∧ C' = insert v (C.erase u))) := by
  cases h with
  | place w hw hn hp =>
    rcases Finset.mem_insert.mp hv' with rfl | h
    · exact ⟨hw, hp, Or.inl rfl⟩
    · exact absurd h hv
  | remove u _ _ => exact absurd (Finset.mem_of_mem_erase hv') hv
  | slide u w hs hw hn hu hp hk =>
    rcases Finset.mem_insert.mp hv' with rfl | h
    · exact ⟨hw, hp, Or.inr ⟨hs, u, hu, hk, rfl⟩⟩
    · exact absurd (Finset.mem_of_mem_erase h) hv

/-- A vertex that is pebbled at the end of a run from `S` and not in `S` was placed by some move. -/
theorem Reach.exists_put {S D : Finset V} (h : Reach G sl keep P S D) {v : V} (hv : v ∈ D)
    (hS : v ∉ S) : ∃ C E, Step G sl keep C E ∧ v ∉ C ∧ v ∈ E ∧ P C ∧ P E := by
  induction h with
  | refl => exact absurd hv hS
  | @step D E hr hs hE ih =>
    by_cases hvD : v ∈ D
    · exact ih hvD
    · exact ⟨D, E, hs, hvD, hv, hr.start_P.2, hE⟩

/-- Along a run from `S`, every predecessor of a pebbled vertex `v ∉ S` was pebbled at some
configuration of the run (a prefix run reaches it). -/
theorem Reach.ever_pred {S D : Finset V} (h : Reach G sl keep P S D) {v u : V} (hv : v ∈ D)
    (hS : v ∉ S) (hu : u ∈ G.pred v) : ∃ E, u ∈ E ∧ Reach G sl keep P S E := by
  induction h with
  | refl => exact absurd hv hS
  | @step D E hr hs hE ih =>
    by_cases hvD : v ∈ D
    · exact ih hvD
    · obtain ⟨_, hp, _⟩ := hs.put hvD hv
      exact ⟨D, hp hu, hr⟩

/-- Ancestors (via `TransGen`) of a vertex that is pebbled at some configuration of a run from
`∅` are pebbled at some configuration of the run. -/
theorem Reach.ever_anc {D : Finset V} (h : Reach G sl keep P ∅ D) {v u : V}
    (hv : v ∈ D) (hu : Relation.TransGen (fun a b => a ∈ G.pred b) u v) :
    ∃ E, u ∈ E ∧ Reach G sl keep P ∅ E := by
  have key : ∀ v, Relation.TransGen (fun a b => a ∈ G.pred b) u v →
      (∃ E, v ∈ E ∧ Reach G sl keep P ∅ E) → ∃ E, u ∈ E ∧ Reach G sl keep P ∅ E := by
    intro v hu
    induction hu with
    | single hab =>
      rintro ⟨E, hE, hr⟩
      exact hr.ever_pred hE (Finset.notMem_empty _) hab
    | tail _ hbc ih =>
      rintro ⟨E, hE, hr⟩
      exact ih (hr.ever_pred hE (Finset.notMem_empty _) hbc)
  exact key v hu ⟨D, hv, h⟩

/-- Reach gives a sequence of configurations (a run in the manuscript's sense). -/
theorem Reach.toRun {C D : Finset V} (h : Reach G sl keep P C D) :
    ∃ (f : ℕ → Finset V) (T : ℕ), f 0 = C ∧ f T = D ∧
      (∀ t < T, Step G sl keep (f t) (f (t + 1))) ∧ ∀ t ≤ T, P (f t) := by
  induction h with
  | refl hC => exact ⟨fun _ => _, 0, rfl, rfl, by simp, fun t ht => by simpa using hC⟩
  | @step D E hr hs hE ih =>
    obtain ⟨f, T, h0, hT, hst, hP⟩ := ih
    refine ⟨fun t => if t ≤ T then f t else E, T + 1, by simp [h0], by simp, ?_, ?_⟩
    · intro t ht
      by_cases htT : t < T
      · simp [htT.le, show t + 1 ≤ T from htT, hst t htT]
      · have : t = T := by omega
        subst this
        simpa [hT] using hs
    · intro t ht
      by_cases htT : t ≤ T
      · simpa [htT] using hP t htT
      · simpa [htT] using hE

/-- A segment of a sequence of moves is a `Reach`. -/
theorem run_reach {f : ℕ → Finset V} {s : ℕ} {P : Finset V → Prop} :
    ∀ e, s ≤ e → (∀ t, s ≤ t → t < e → Step G sl keep (f t) (f (t + 1))) →
      (∀ t, s ≤ t → t ≤ e → P (f t)) → Reach G sl keep P (f s) (f e) := by
  intro e hse
  induction e, hse using Nat.le_induction with
  | base => intro _ hP; exact Reach.refl _ (hP s le_rfl le_rfl)
  | succ e hse ih =>
    intro hst hP
    exact (ih (fun t h1 h2 => hst t h1 (by omega)) (fun t h1 h2 => hP t h1 (by omega))).step
      (hst e hse (by omega)) (hP (e + 1) (by omega) le_rfl)

/-- The sequence formulation of the manuscript (a run from `∅` with peak at most `k` that puts
a pebble on the sink) agrees with `Feasible`. -/
theorem feasible_iff_run (G : Dag V) (sl : Bool) (k : ℕ) :
    Feasible G sl k ↔ ∃ (f : ℕ → Finset V) (T : ℕ), f 0 = ∅ ∧
      (∀ t < T, Step G sl ∅ (f t) (f (t + 1))) ∧ (∃ t ≤ T, G.sink ∈ f t) ∧
      ∀ t ≤ T, (f t).card ≤ k := by
  constructor
  · rintro ⟨D, hD, h⟩
    obtain ⟨f, T, h0, hT, hst, hP⟩ := h.toRun
    exact ⟨f, T, h0, hst, ⟨T, le_rfl, hT ▸ hD⟩, hP⟩
  · rintro ⟨f, T, h0, hst, ⟨t, ht, hs⟩, hP⟩
    refine ⟨f t, hs, ?_⟩
    have := run_reach (G := G) (sl := sl) (keep := ∅) (f := f) (s := 0)
      (P := fun C : Finset V => C.card ≤ k) t (Nat.zero_le _)
      (fun t' _ h2 => hst t' (by omega)) (fun t' _ h2 => hP t' (by omega))
    rwa [h0] at this

/-! ### Restriction (Lemma A and A') -/

/-- Restriction of a configuration to a vertex set. -/
noncomputable def rs (W : Set V) (C : Finset V) : Finset V := C.filter (· ∈ W)

/-- `G'` is a restriction of `G` to `W`: the vertices are `W`, predecessors are a sub-map, closed
in `W`, and a predecessor of `w` that is missing from `G'` lies outside `W`. -/
structure IsRestr (G G' : Dag V) (W : Set V) : Prop where
  verts_eq : G'.verts = W
  pred_sub : ∀ w ∈ W, G'.pred w ⊆ G.pred w
  pred_mem : ∀ w ∈ W, ∀ u ∈ G'.pred w, u ∈ W
  pred_cov : ∀ w ∈ W, ∀ u ∈ G.pred w, u ∈ G'.pred w ∨ u ∉ W

theorem card_rs_le (W : Set V) (C : Finset V) : (rs W C).card ≤ C.card :=
  Finset.card_filter_le _ _

theorem rs_insert (W : Set V) (v : V) (C : Finset V) :
    rs W (insert v C) = if v ∈ W then insert v (rs W C) else rs W C := by
  unfold rs; rw [Finset.filter_insert]

theorem rs_erase (W : Set V) (u : V) (C : Finset V) : rs W (C.erase u) = (rs W C).erase u := by
  unfold rs; rw [Finset.filter_erase]

theorem rs_empty (W : Set V) : rs W (∅ : Finset V) = ∅ := by simp [rs]

theorem mem_rs {W : Set V} {C : Finset V} {x : V} : x ∈ rs W C ↔ x ∈ C ∧ x ∈ W := by
  simp [rs]

theorem Step.restrict {G G' : Dag V} {W : Set V} (hR : IsRestr G G' W) {C C' : Finset V}
    (h : Step G sl keep C C') : rs W C' = rs W C ∨ Step G' sl keep (rs W C) (rs W C') := by
  cases h with
  | place v hv hn hp =>
    rw [rs_insert]
    by_cases hW : v ∈ W
    · simp only [hW, ↓reduceIte]; right
      refine Step.place _ v (hR.verts_eq ▸ hW) (by simp [mem_rs, hn]) ?_
      intro u hu
      exact mem_rs.mpr ⟨hp (hR.pred_sub v hW hu), hR.pred_mem v hW u hu⟩
    · simp only [hW, ↓reduceIte]; left; trivial
  | remove u hu hk =>
    rw [rs_erase]
    by_cases hW : u ∈ W
    · right; exact Step.remove _ u (mem_rs.mpr ⟨hu, hW⟩) hk
    · left; apply Finset.erase_eq_of_notMem; simp [mem_rs, hW]
  | slide u v hs hv hn hu hp hk =>
    rw [rs_insert, rs_erase]
    by_cases hW : v ∈ W
    · simp only [hW, ↓reduceIte]
      rcases hR.pred_cov v hW u hu with hu' | huW
      · right
        refine Step.slide _ u v hs (hR.verts_eq ▸ hW) (by simp [mem_rs, hn]) hu' ?_ hk
        intro x hx
        exact mem_rs.mpr ⟨hp (hR.pred_sub v hW hx), hR.pred_mem v hW x hx⟩
      · right
        have : (rs W C).erase u = rs W C := by
          apply Finset.erase_eq_of_notMem; simp [mem_rs, huW]
        rw [this]
        refine Step.place _ v (hR.verts_eq ▸ hW) (by simp [mem_rs, hn]) ?_
        intro x hx
        have := hR.pred_sub v hW hx
        exact mem_rs.mpr ⟨hp this, hR.pred_mem v hW x hx⟩
    · simp only [hW, ↓reduceIte]
      by_cases huW : u ∈ W
      · right; exact Step.remove _ u (mem_rs.mpr ⟨hp hu, huW⟩) hk
      · left; apply Finset.erase_eq_of_notMem; simp [mem_rs, huW]

/-- Lemma A / A' (restriction of runs): if `G'` restricts `G` to `W`, a run of `G` restricts to
a run of `G'` (repeated configurations dropped, i.e. `Reach` allows no stuttering because
equal consecutive restrictions are simply merged), with sizes no larger. -/
theorem Reach.restrict {G G' : Dag V} {W : Set V} (hR : IsRestr G G' W) {P P' : Finset V → Prop}
    {C D : Finset V} (h : Reach G sl keep P C D) (hP : ∀ E, P E → P' (rs W E)) :
    Reach G' sl keep P' (rs W C) (rs W D) := by
  induction h with
  | refl hC => exact Reach.refl _ (hP _ hC)
  | @step D E hr hs hE ih =>
    rcases hs.restrict hR with h | h
    · rw [h]; exact ih
    · exact ih.step h (hP _ hE)

end Dag

end Formal.Stats.TransformerPebbling
