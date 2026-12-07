import Formal.Stats.TransformerPebbling.OneShot

/-!
# A simulation principle for one-shot upper bounds (unit weights)

`Sim G sl k D C` says: the computed set `D` is reachable by a one-shot order of step cost at most
`k`, and the live vertices of `D` are among a pebble set `C ⊆ D` with `|C| ≤ k`. Placing, sliding
and removing pebbles keep the invariant; removal requires that the vertex be dead.
-/

namespace Formal.Stats.TransformerPebbling

open Dag

variable {V : Type*} [DecidableEq V]

namespace Dag

open scoped Classical

/-- `D` is computed by some one-shot order with all step costs `≤ k` (unit weights). -/
def OSet (G : Dag V) (sl : Bool) (k : ℕ) (D : Finset V) : Prop :=
  ∃ σ : List V, σ.toFinset = D ∧ OrderOK G sl (fun _ => 1) k ∅ σ

theorem OSet.step {G : Dag V} {sl : Bool} {k : ℕ} {D : Finset V} (h : OSet G sl k D) {v : V}
    (hv : v ∈ G.verts) (hn : v ∉ D) (hp : G.pred v ⊆ D)
    (hc : stepCost G sl (fun _ => 1) D v ≤ k) : OSet G sl k (insert v D) := by
  obtain ⟨σ, rfl, hok⟩ := h
  refine ⟨σ ++ [v], by ext x; simp [or_comm], ?_⟩
  rw [OrderOK_append]
  refine ⟨hok, ?_⟩
  simp only [Finset.empty_union, OrderOK]
  exact ⟨hv, hn, hp, hc, trivial⟩

theorem stepCost_unit_le {G : Dag V} (sl : Bool) (D : Finset V) (v : V) :
    stepCost G sl (fun _ => 1) D v ≤ (liveSet G D).card + 1 := by
  unfold stepCost
  cases sl <;> simp <;> omega

/-- The simulation invariant. -/
structure Sim (G : Dag V) (sl : Bool) (k : ℕ) (D C : Finset V) : Prop where
  os : OSet G sl k D
  live : liveSet G D ⊆ C
  sub : C ⊆ D
  card : C.card ≤ k

theorem Sim.place {G : Dag V} {sl : Bool} {k : ℕ} {D C : Finset V} (h : Sim G sl k D C) {v : V}
    (hv : v ∈ G.verts) (hn : v ∉ D) (hp : G.pred v ⊆ C) (hc : C.card + 1 ≤ k) :
    Sim G sl k (insert v D) (insert v C) := by
  have hL : (liveSet G D).card ≤ C.card := Finset.card_le_card h.live
  refine ⟨h.os.step hv hn (hp.trans h.sub) ?_, ?_, ?_, ?_⟩
  · exact le_trans (stepCost_unit_le sl D v) (by omega)
  · exact (liveSet_insert_subset D v).trans (Finset.insert_subset_insert _ h.live)
  · exact Finset.insert_subset_insert _ h.sub
  · exact le_trans (Finset.card_insert_le _ _) hc

/-- `u` is dead in `D`: not the sink and all its successors are in `D`. -/
def Dead (G : Dag V) (D : Finset V) (u : V) : Prop :=
  u ≠ G.sink ∧ ∀ z ∈ G.verts, u ∈ G.pred z → z ∈ D

theorem Sim.remove {G : Dag V} {sl : Bool} {k : ℕ} {D C : Finset V} (h : Sim G sl k D C) {u : V}
    (hu : u ∈ C) (hd : Dead G D u) : Sim G sl k D (C.erase u) := by
  refine ⟨h.os, ?_, fun x hx => h.sub (Finset.mem_of_mem_erase hx),
    le_trans (Finset.card_erase_le) h.card⟩
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_, h.live hx⟩
  rintro rfl
  simp only [liveSet, Finset.mem_filter] at hx
  rcases hx.2 with h1 | ⟨z, hz, hxz, hzD⟩
  · exact hd.1 h1
  · exact hzD (hd.2 z hz hxz)

theorem Sim.slide {G : Dag V} {k : ℕ} {D C : Finset V} (h : Sim G true k D C) {u v : V}
    (hv : v ∈ G.verts) (hn : v ∉ D) (hu : u ∈ G.pred v) (hp : G.pred v ⊆ C)
    (hd : Dead G (insert v D) u) : Sim G true k (insert v D) (insert v (C.erase u)) := by
  have huC : u ∈ C := hp hu
  have hpl : u ∈ liveSet G D := by
    simp only [liveSet, Finset.mem_filter]
    exact ⟨h.sub huC, Or.inr ⟨v, hv, hu, hn⟩⟩
  have hL : (liveSet G D).card ≤ C.card := Finset.card_le_card h.live
  have hL1 : 1 ≤ (liveSet G D).card := Finset.card_pos.mpr ⟨u, hpl⟩
  have hfr : u ∈ freedSet G D v := by
    simp only [freedSet, Finset.mem_filter]
    exact ⟨hu, hd.1, hd.2⟩
  have hf1 : 1 ≤ ∑ x ∈ freedSet G D v, (1 : ℕ) := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_pos.mpr ⟨u, hfr⟩
  refine ⟨h.os.step hv hn (hp.trans h.sub) ?_, ?_, ?_, ?_⟩
  · have hkk := h.card
    unfold stepCost
    simp only [↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one] at hf1 ⊢
    omega
  · intro x hx
    have hx1 := liveSet_insert_subset D v hx
    rcases Finset.mem_insert.mp hx1 with rfl | hxl
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, h.live hxl⟩)
      rintro rfl
      simp only [liveSet, Finset.mem_filter] at hx
      rcases hx.2 with h1 | ⟨z, hz, hxz, hzD⟩
      · exact hd.1 h1
      · exact hzD (hd.2 z hz hxz)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (h.sub (Finset.mem_of_mem_erase hx))
  · exact le_trans (card_slide_le v huC) h.card

/-- Slide when sliding is allowed, otherwise place then remove (needs one more pebble). -/
theorem Sim.slide' {G : Dag V} {sl : Bool} {k : ℕ} {D C : Finset V} (h : Sim G sl k D C)
    {u v : V} (hv : v ∈ G.verts) (hn : v ∉ D) (hu : u ∈ G.pred v) (hp : G.pred v ⊆ C)
    (hd : Dead G (insert v D) u) (hk : sl = true ∨ C.card + 1 ≤ k) :
    Sim G sl k (insert v D) (insert v (C.erase u)) := by
  cases sl
  · have h1 := h.place hv hn hp (by simpa using hk)
    have hvu : v ≠ u := fun e => hn (e ▸ h.sub (hp hu))
    have h2 := h1.remove (u := u) (Finset.mem_insert_of_mem (hp hu)) hd
    rwa [Finset.erase_insert_of_ne hvu] at h2
  · exact Sim.slide h hv hn hu hp hd

theorem Sim.cast {G : Dag V} {sl : Bool} {k : ℕ} {D C D' C' : Finset V} (h : Sim G sl k D C)
    (hD : D = D') (hC : C = C') : Sim G sl k D' C' := hD ▸ hC ▸ h

/-- A full computed set with a legal order gives a feasible one-shot schedule. -/
theorem Sim.feasible {G : Dag V} {sl : Bool} {k : ℕ} {D C : Finset V} (h : Sim G sl k D C)
    (hD : ∀ v, v ∈ D ↔ v ∈ G.verts) : OneShotFeasible G sl (fun _ => 1) k := by
  obtain ⟨σ, hσ, hok⟩ := h.os
  exact ⟨σ, fun v => by rw [← List.mem_toFinset, hσ, hD], hok⟩

theorem Sim.start {G : Dag V} {sl : Bool} {k : ℕ} (hk : 1 ≤ k) {v : V} (hv : v ∈ G.verts)
    (hp : G.pred v = ∅) (hsink : v ≠ G.sink) :
    Sim G sl k {v} {v} := by
  have hos : OSet G sl k ∅ := ⟨[], rfl, trivial⟩
  have := hos.step hv (Finset.notMem_empty v) (by simp [hp]) (by
    have := stepCost_unit_le (G := G) sl ∅ v
    have h0 : liveSet G (∅ : Finset V) = ∅ := by simp [liveSet]
    rw [h0] at this; simp at this; omega)
  refine ⟨by simpa using this, ?_, subset_rfl, by simpa using hk⟩
  intro x hx; exact liveSet_subset _ hx


theorem Sim.remove_set {G : Dag V} {sl : Bool} {k : ℕ} {D C : Finset V} (h : Sim G sl k D C)
    (S : Finset V) (hS : S ⊆ C) (hd : ∀ u ∈ S, Dead G D u) : Sim G sl k D (C \ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert a S ha ih =>
    have h1 := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
      (fun u hu => hd u (Finset.mem_insert_of_mem hu))
    have haC : a ∈ C \ S := Finset.mem_sdiff.mpr ⟨hS (Finset.mem_insert_self _ _), ha⟩
    have := h1.remove haC (hd a (Finset.mem_insert_self _ _))
    refine this.cast rfl ?_
    ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto

end Dag

end Formal.Stats.TransformerPebbling
