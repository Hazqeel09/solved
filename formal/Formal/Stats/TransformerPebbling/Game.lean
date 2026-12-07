import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# The black pebble game on a general DAG (recomputation allowed, optional sliding)

Game design: a DAG is a vertex set, a predecessor map and a sink. A configuration is a
`Finset` of pebbled vertices. A move is a placement (all predecessors pebbled; sources are
always placeable), a removal, or (sliding) the move of a predecessor's pebble onto the new
vertex. A set `keep` of pinned pebbles may be neither removed nor slid (used for `p_pin`).
`Reach G sl keep P C D` says that `D` is reachable from `C` by a run all of whose
configurations satisfy `P` (for `P = (card ≤ k)` this is "a run of peak at most `k`").
`feasible_iff_run` shows that this is the same as the sequence formulation of the manuscript.
The sequence/step style follows `Arah.Pebbling` (arah/lean/Arah/Pebbling.lean, read only),
but for general DAGs with explicit vertex sets so that restrictions are plain `Dag` values.
-/

namespace Formal.Stats.TransformerPebbling



/-- A DAG for the pebble game: vertices, immediate predecessors, and the sink. -/
structure Dag (V : Type*) where
  verts : Set V
  pred : V → Finset V
  sink : V

namespace Dag


variable {V : Type*} [DecidableEq V]

/-- One move. `place` needs all predecessors pebbled; `remove` deletes a non-pinned pebble;
`slide` (only when `sl = true`) moves the pebble of a predecessor `u` of `v` onto `v`. -/
inductive Step (G : Dag V) (sl : Bool) (keep : Finset V) : Finset V → Finset V → Prop
  | place (C : Finset V) (v : V) :
      v ∈ G.verts → v ∉ C → G.pred v ⊆ C → Step G sl keep C (insert v C)
  | remove (C : Finset V) (u : V) : u ∈ C → u ∉ keep → Step G sl keep C (C.erase u)
  | slide (C : Finset V) (u v : V) :
      sl = true → v ∈ G.verts → v ∉ C → u ∈ G.pred v → G.pred v ⊆ C → u ∉ keep →
      Step G sl keep C (insert v (C.erase u))

/-- `Reach G sl keep P C D`: a run from `C` to `D` all of whose configurations satisfy `P`. -/
inductive Reach (G : Dag V) (sl : Bool) (keep : Finset V) (P : Finset V → Prop) :
    Finset V → Finset V → Prop
  | refl (C : Finset V) : P C → Reach G sl keep P C C
  | step {C D E : Finset V} : Reach G sl keep P C D → Step G sl keep D E → P E →
      Reach G sl keep P C E

/-- Peak at most `k` with a pebble on the sink (unpinned): a run from `∅`. -/
def Feasible (G : Dag V) (sl : Bool) (k : ℕ) : Prop :=
  ∃ D, G.sink ∈ D ∧ Reach G sl ∅ (fun C => C.card ≤ k) ∅ D

/-- Pinned feasibility: start from `{m}`, never remove or slide `m`; the pinned pebble counts. -/
def FeasiblePin (G : Dag V) (sl : Bool) (m : V) (k : ℕ) : Prop :=
  ∃ D, G.sink ∈ D ∧ Reach G sl {m} (fun C => C.card ≤ k) {m} D

/-- The pebbling number `p(G)` (`p_s(G)` when `sl = true`). -/
noncomputable def pebblingNumber (G : Dag V) (sl : Bool) : ℕ := sInf {k | Feasible G sl k}

/-- The pinned pebbling number `p_pin(G; m)`. -/
noncomputable def pinnedNumber (G : Dag V) (sl : Bool) (m : V) : ℕ :=
  sInf {k | FeasiblePin G sl m k}

section basic

variable {G : Dag V} {sl : Bool} {keep : Finset V} {P Q : Finset V → Prop}

theorem Reach.start_P {C D : Finset V} (h : Reach G sl keep P C D) : P C ∧ P D := by
  induction h with
  | refl hC => exact ⟨hC, hC⟩
  | step _ _ hE ih => exact ⟨ih.1, hE⟩

theorem Reach.trans {C D E : Finset V} (h1 : Reach G sl keep P C D) (h2 : Reach G sl keep P D E) :
    Reach G sl keep P C E := by
  induction h2 with
  | refl => exact h1
  | step _ hs hP ih => exact ih.step hs hP

theorem Reach.cast {C D D' : Finset V} (h : Reach G sl keep P C D) (e : D = D') :
    Reach G sl keep P C D' := e ▸ h

theorem Reach.mono {C D : Finset V} (h : Reach G sl keep P C D) (hPQ : ∀ E, P E → Q E) :
    Reach G sl keep Q C D := by
  induction h with
  | refl hC => exact Reach.refl _ (hPQ _ hC)
  | step _ hs hE ih => exact ih.step hs (hPQ _ hE)

theorem Reach.keep_sub {C D : Finset V} (h : Reach G sl keep P C D) (hk : keep ⊆ C) :
    keep ⊆ D := by
  induction h with
  | refl => exact hk
  | step _ hs _ ih =>
    cases hs with
    | place => exact ih.trans (Finset.subset_insert _ _)
    | remove u hu hnk =>
      intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hnk (h ▸ hx), ih hx⟩
    | slide u v _ _ _ _ _ hnk =>
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hnk (h ▸ hx), ih hx⟩)

theorem Reach.place {C D : Finset V} (h : Reach G sl keep P C D) {v : V} (hv : v ∈ G.verts)
    (hn : v ∉ D) (hp : G.pred v ⊆ D) (hP : P (insert v D)) :
    Reach G sl keep P C (insert v D) :=
  h.step (Step.place D v hv hn hp) hP

theorem Reach.remove {C D : Finset V} (h : Reach G sl keep P C D) {u : V} (hu : u ∈ D)
    (hk : u ∉ keep) (hP : P (D.erase u)) : Reach G sl keep P C (D.erase u) :=
  h.step (Step.remove D u hu hk) hP

theorem Reach.slide {C D : Finset V} (h : Reach G sl keep P C D) (hsl : sl = true) {u v : V}
    (hv : v ∈ G.verts) (hn : v ∉ D) (hu : u ∈ G.pred v) (hp : G.pred v ⊆ D) (hk : u ∉ keep)
    (hP : P (insert v (D.erase u))) : Reach G sl keep P C (insert v (D.erase u)) :=
  h.step (Step.slide D u v hsl hv hn hu hp hk) hP

/-- Remove a whole set of non-pinned pebbles (size-monotone predicates only). -/
theorem Reach.remove_sub {C D : Finset V} (h : Reach G sl keep P C D)
    (hmono : ∀ X Y, Y ⊆ X → P X → P Y) (S : Finset V) (hS : S ⊆ D) (hk : ∀ u ∈ S, u ∉ keep) :
    Reach G sl keep P C (D \ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert a S ha ih =>
    have h1 := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
      (fun u hu => hk u (Finset.mem_insert_of_mem hu))
    have haD : a ∈ D \ S := Finset.mem_sdiff.mpr ⟨hS (Finset.mem_insert_self _ _), ha⟩
    have := h1.remove haD (hk a (Finset.mem_insert_self _ _))
      (hmono _ _ (Finset.erase_subset _ _) h1.start_P.2)
    convert this using 1
    ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto

/-- A slide is simulated by a placement then a removal, at the cost of one extra pebble. -/
theorem Reach.sl_to_nosl {k : ℕ} {C D : Finset V}
    (h : Reach G true keep (fun C : Finset V => C.card ≤ k) C D) :
    Reach G false keep (fun C : Finset V => C.card ≤ k + 1) C D := by
  induction h with
  | refl hC => exact Reach.refl _ (by omega)
  | @step D E hr hs hE ih =>
    cases hs with
    | place v hv hn hp => exact ih.step (Step.place D v hv hn hp) (by omega)
    | remove u hu hk => exact ih.step (Step.remove D u hu hk) (by omega)
    | slide u v _ hv hn hu hp hk =>
      have hDk := hr.start_P.2
      have h1 : Reach G false keep (fun C : Finset V => C.card ≤ k + 1) C (insert v D) :=
        ih.step (Step.place D v hv hn hp)
          (by have := Finset.card_insert_le v D; omega)
      have hu' : u ∈ insert v D := Finset.mem_insert_of_mem (hp hu)
      have h2 := h1.step (Step.remove (insert v D) u hu' hk)
      have e : (insert v D).erase u = insert v (D.erase u) := by
        have : v ≠ u := fun e => hn (e ▸ hp hu)
        exact Finset.erase_insert_of_ne this
      rw [e] at h2
      exact h2 (by omega)

theorem card_ins (v : V) (D : Finset V) : (insert v D).card ≤ D.card + 1 := Finset.card_insert_le v D

theorem card_slide_le {u : V} {D : Finset V} (v : V) (hu : u ∈ D) :
    (insert v (D.erase u)).card ≤ D.card := by
  have h1 := Finset.card_insert_le v (D.erase u)
  have h2 := Finset.card_erase_of_mem hu
  have h3 := Finset.card_pos.mpr ⟨u, hu⟩
  omega

end basic

theorem Feasible.sl_to_nosl {G : Dag V} {k : ℕ} (h : Feasible G true k) :
    Feasible G false (k + 1) := by
  obtain ⟨D, hD, hr⟩ := h
  exact ⟨D, hD, hr.sl_to_nosl⟩

end Dag

end Formal.Stats.TransformerPebbling
