import Formal.Stats.TransformerPebbling.Series

/-!
# Series reduction for black pebbling with recomputation (cut vertex, threshold game)

Companion of `results/sp-recompute-pebbling/PROOF.md`, Theorem 1. The game definitions
(`Dag`, `Step`, `Reach`, `Feasible`, `pebblingNumber`) are those of
`Formal.Stats.TransformerPebbling.Game`, and the cut-vertex setting (`IsCut`, `G1`, `G2`) is that
of `Formal.Stats.TransformerPebbling.Series`; nothing is redefined.

For a cut vertex `m` of a single-sink DAG `G` put `c = p(G1)`. The *threshold game* on `G2`
is the pebble game on `G2` (sliding as in `G`) in which the source `m` may be placed on a
configuration `C` only if `|C| + c ≤ k`. Theorem 1: `G` has a run with peak at most `k` that
pebbles the sink iff `c ≤ k` and the threshold game on `G2` reaches a configuration containing
the sink with peak at most `k`. Both directions are proved by explicit simulations.
-/

namespace Formal.Stats.SPPebbling

open Formal.Stats.TransformerPebbling Formal.Stats.TransformerPebbling.Dag Classical

variable {V : Type*} [DecidableEq V]

/-- The threshold game on `H` (a DAG in which `m` is a source): configurations reachable from `∅`
with at most `k` pebbles, where `m` may be placed on `C` only if `|C| + c ≤ k`. -/
inductive TReach (H : Dag V) (m : V) (sl : Bool) (c k : ℕ) : Finset V → Prop
  | init : TReach H m sl c k ∅
  | place {C : Finset V} {v : V} : TReach H m sl c k C → v ∈ H.verts → v ∉ C → H.pred v ⊆ C →
      (insert v C).card ≤ k → (v = m → C.card + c ≤ k) → TReach H m sl c k (insert v C)
  | remove {C : Finset V} {u : V} : TReach H m sl c k C → u ∈ C → TReach H m sl c k (C.erase u)
  | slide {C : Finset V} {u v : V} : sl = true → TReach H m sl c k C → v ∈ H.verts → v ∉ C →
      u ∈ H.pred v → H.pred v ⊆ C → TReach H m sl c k (insert v (C.erase u))

/-- The threshold game reaches a configuration containing the sink. -/
def TFeasible (H : Dag V) (m : V) (sl : Bool) (c k : ℕ) : Prop :=
  ∃ D, H.sink ∈ D ∧ TReach H m sl c k D

theorem TReach.card_le {H : Dag V} {m : V} {sl : Bool} {c k : ℕ} {C : Finset V}
    (h : TReach H m sl c k C) : C.card ≤ k := by
  induction h with
  | init => simp
  | place _ _ _ _ hk _ _ => exact hk
  | remove _ _ ih => exact le_trans (Finset.card_erase_le) ih
  | @slide C u v _ _ _ _ hu hp ih => exact le_trans (card_slide_le v (hp hu)) ih

theorem TReach.subset_verts {H : Dag V} {m : V} {sl : Bool} {c k : ℕ} {C : Finset V}
    (h : TReach H m sl c k C) : ∀ x ∈ C, x ∈ H.verts := by
  induction h with
  | init => simp
  | place _ hv _ _ _ _ ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact ih x hx
  | remove _ _ ih => exact fun x hx => ih x (Finset.mem_of_mem_erase hx)
  | slide _ _ hv _ _ _ ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact ih x (Finset.mem_of_mem_erase hx)

/-! ### Reach facts -/

theorem _root_.Formal.Stats.TransformerPebbling.Dag.Reach.subset_verts' {G : Dag V} {sl : Bool} {keep : Finset V} {P : Finset V → Prop}
    {C D : Finset V} (h : Reach G sl keep P C D) (hC : ∀ x ∈ C, x ∈ G.verts) :
    ∀ x ∈ D, x ∈ G.verts := by
  induction h with
  | refl => exact hC
  | step _ hs _ ih =>
    cases hs with
    | place v hv _ _ =>
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact ih x hx
    | remove u _ _ => exact fun x hx => ih x (Finset.mem_of_mem_erase hx)
    | slide u v _ hv _ _ _ _ =>
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact ih x (Finset.mem_of_mem_erase hx)

/-! ### The two sides of a cut vertex -/

section cut

variable {G : Dag V} {m : V}

/-- `V1 = {m} ∪ anc(m)`. -/
def W1 (G : Dag V) (m : V) : Set V := (G1 G m).verts

/-- `V2 ∖ {m}`. -/
def W2 (G : Dag V) (m : V) : Set V := {x | x ∈ (G2 G m).verts ∧ x ≠ m}

theorem W1_sub (x : V) (h : x ∈ W1 G m) : x ∈ G.verts := h.1

theorem W2_sub (x : V) (h : x ∈ W2 G m) : x ∈ G.verts := h.1.1

theorem m_W1 (hc : IsCut G m) : m ∈ W1 G m := ⟨hc.m_mem, Or.inl rfl⟩

theorem not_m_W2 : m ∉ W2 G m := fun h => h.2 rfl

theorem W1_W2_disjoint (hG : Wf G) {x : V} (h1 : x ∈ W1 G m) (h2 : x ∈ W2 G m) : False := by
  obtain ⟨hx, hxm | hxm⟩ := h1
  · exact h2.2 hxm
  · rcases h2.1.2 with h | h
    · exact h2.2 h
    · exact hG.no_cycle hx (Relation.TransGen.trans hxm h)

theorem cover_W (hG : Wf G) (hc : IsCut G m) {x : V} (hx : x ∈ G.verts) :
    x ∈ W1 G m ∨ x ∈ W2 G m := by
  rcases hc.cover x hx with h | h | h
  · exact Or.inl ⟨hx, Or.inl h⟩
  · exact Or.inl ⟨hx, Or.inr h⟩
  · refine Or.inr ⟨⟨hx, Or.inr h⟩, ?_⟩
    rintro rfl
    exact hG.no_cycle hx h

theorem W1_pred {v u : V} (hv : v ∈ W1 G m) (hu : u ∈ G.pred v) (hG : Wf G) : u ∈ W1 G m := by
  have := (restr1 (m := m) hG).pred_mem v hv u hu
  exact this

theorem W2_pred (hG : Wf G) (hc : IsCut G m) {v u : V} (hv : v ∈ W2 G m) (hu : u ∈ G.pred v) :
    u = m ∨ u ∈ W2 G m := by
  have hvm : v ≠ m := hv.2
  have hu' : u ∈ (G2 G m).pred v := by
    show u ∈ (if v = m then ∅ else G.pred v)
    rw [if_neg hvm]; exact hu
  have := (restr2 hG hc).pred_mem v hv.1 u hu'
  by_cases h : u = m
  · exact Or.inl h
  · exact Or.inr ⟨this, h⟩

theorem G2_pred_of_ne {v : V} (hv : v ≠ m) : (G2 G m).pred v = G.pred v := if_neg hv

theorem G1_pred (v : V) : (G1 G m).pred v = G.pred v := rfl

theorem W1_G2 (hG : Wf G) (hc : IsCut G m) {x : V} (h1 : x ∈ W1 G m) (h2 : x ∈ (G2 G m).verts) :
    x = m := by
  by_contra hne
  exact W1_W2_disjoint hG h1 ⟨h2, hne⟩

end cut

/-! ### Rs helpers -/

theorem rs_ins_in {W : Set V} {v : V} (hv : v ∈ W) (C : Finset V) :
    rs W (insert v C) = insert v (rs W C) := by
  rw [rs_insert, if_pos hv]

theorem rs_ins_out {W : Set V} {v : V} (hv : v ∉ W) (C : Finset V) :
    rs W (insert v C) = rs W C := by
  rw [rs_insert, if_neg hv]

theorem rs_erase_out {W : Set V} {u : V} (hu : u ∉ W) (C : Finset V) :
    (rs W C).erase u = rs W C := by
  apply Finset.erase_eq_of_notMem
  intro h; exact hu (mem_rs.mp h).2

theorem card_split {W1 W2 : Set V} (hd : ∀ x, x ∈ W1 → x ∈ W2 → False) (D : Finset V) :
    (rs W1 D).card + (rs W2 D).card ≤ D.card := by
  have hdis : Disjoint (rs W1 D) (rs W2 D) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hd x (mem_rs.mp h1).2 (mem_rs.mp h2).2
  rw [← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card (fun x hx => by
    rcases Finset.mem_union.mp hx with h | h <;> exact (mem_rs.mp h).1)

/-! ### Direction `⇐`: a threshold run is a run of `G` -/

section lift

variable {G : Dag V} {m : V} {sl : Bool}

/-- Lift a run of `G1` on top of a fixed set `C` disjoint from `V1`. -/
theorem reach_offset {c k : ℕ} {C F : Finset V} (hC : ∀ x ∈ C, x ∉ W1 G m)
    (hk : C.card + c ≤ k) (hW : Wf G)
    (h : Reach (G1 G m) sl ∅ (fun X : Finset V => X.card ≤ c) ∅ F) :
    Reach G sl ∅ (fun X : Finset V => X.card ≤ k) C (C ∪ F) := by
  have hF := h.subset_verts' (fun x hx => absurd hx (Finset.notMem_empty x))
  induction h with
  | refl hX =>
    have : C ∪ (∅ : Finset V) = C := Finset.union_empty C
    rw [this]
    exact Reach.refl _ (by omega)
  | @step D E hr hs hE ih =>
    have hD := hr.subset_verts' (fun x hx => absurd hx (Finset.notMem_empty x))
    have ih' := ih hD
    cases hs with
    | place v hv hn hp =>
      have hvC : v ∉ C := fun h => hC v h hv
      have e : C ∪ insert v D = insert v (C ∪ D) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [e]
      refine ih'.place hv.1 (by simp [hvC, hn]) ?_ ?_
      · intro u hu
        exact Finset.mem_union_right _ (hp hu)
      · have h1 : (insert v (C ∪ D)).card ≤ C.card + (insert v D).card := by
          rw [← e]; exact Finset.card_union_le _ _
        have h2 : (insert v D).card ≤ c := hE
        omega
    | remove u hu hk' =>
      have huC : u ∉ C := fun h => hC u h (hD u hu)
      have e : C ∪ D.erase u = (C ∪ D).erase u := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact ⟨fun e => huC (e ▸ h), Or.inl h⟩
          · exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h2⟩
      rw [e]
      exact ih'.remove (Finset.mem_union_right _ hu) (Finset.notMem_empty u)
        (le_trans Finset.card_erase_le ih'.start_P.2)
    | slide u v hs hv hn hu hp hk' =>
      have huD : u ∈ D := hp hu
      have huC : u ∉ C := fun h => hC u h (hD u huD)
      have hvC : v ∉ C := fun h => hC v h hv
      have e : C ∪ insert v (D.erase u) = insert v ((C ∪ D).erase u) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (h | h | ⟨h1, h2⟩)
          · exact Or.inr ⟨fun e => huC (e ▸ h), Or.inl h⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, h2 | h2⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
      rw [e]
      refine ih'.slide hs hv.1 (by simp [hvC, hn]) hu (fun x hx => Finset.mem_union_right _ (hp hx))
        (Finset.notMem_empty u) ?_
      have h1 := card_slide_le v (Finset.mem_union_right C huD)
      exact le_trans h1 ih'.start_P.2

/-- Direction `⇐` of Theorem 1: every configuration of the threshold game is reachable in `G`
with the same peak. -/
theorem treach_to_reach (hG : Wf G) (hc : IsCut G m) {c k : ℕ}
    (hF : Feasible (G1 G m) sl c) {C : Finset V} (h : TReach (G2 G m) m sl c k C) :
    Reach G sl ∅ (fun X : Finset V => X.card ≤ k) ∅ C := by
  induction h with
  | init => exact Reach.refl _ (by simp)
  | @place C v hr hv hn hp hk hm ih =>
    by_cases hvm : v = m
    · subst hvm
      obtain ⟨F, hFs, hrF⟩ := hF
      have hCsub := hr.subset_verts
      have hC1 : ∀ x ∈ C, x ∉ W1 G v := by
        intro x hx h1
        have := W1_G2 hG hc h1 (hCsub x hx)
        subst this; exact hn hx
      have h2 := reach_offset (sl := sl) hC1 (hm rfl) hG hrF
      have hF1 := hrF.subset_verts' (fun x hx => absurd hx (Finset.notMem_empty x))
      have h3 := h2.remove_sub (fun X Y hYX hX => le_trans (Finset.card_le_card hYX) hX)
        (F.erase v) (fun x hx => Finset.mem_union_right _ (Finset.mem_of_mem_erase hx))
        (fun u _ => Finset.notMem_empty u)
      have e : (C ∪ F) \ F.erase v = insert v C := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact Or.inr h
          · by_contra hne
            push Not at hne
            exact h' ⟨hne.1, h⟩
        · rintro (rfl | h)
          · exact ⟨Or.inr hFs, fun h => h.1 rfl⟩
          · refine ⟨Or.inl h, fun h' => ?_⟩
            exact hC1 x h (hF1 x h'.2)
      rw [e] at h3
      exact ih.trans h3
    · have hv' : v ∈ G.verts := hv.1
      have hp' : G.pred v ⊆ C := by rw [← G2_pred_of_ne (G := G) hvm]; exact hp
      exact ih.place hv' hn hp' hk
  | @remove C u hr hu ih =>
    exact ih.remove hu (Finset.notMem_empty u) (le_trans Finset.card_erase_le hr.card_le)
  | @slide C u v hsl hr hv hn hu hp ih =>
    have hvm : v ≠ m := by
      rintro rfl
      have : (G2 G v).pred v = ∅ := if_pos rfl
      rw [this] at hu; exact Finset.notMem_empty u hu
    rw [G2_pred_of_ne hvm] at hu hp
    exact ih.slide hsl hv.1 hn hu hp (Finset.notMem_empty u)
      (le_trans (card_slide_le v (hp hu)) hr.card_le)

end lift


/-! ### Direction `⇒`: a run of `G` is simulated by the threshold game -/

/-- The simulation invariant between a configuration `D` of a run of `G` and a configuration `E`
of the threshold game on `G2`. `E` holds `D ∩ (V2 ∖ {m})`, and in addition the pebble `m` exactly
when the part `D ∩ V1` is non-empty and the threshold has once been met since `D ∩ V1` last was
empty (`b`, `c1`); when `m ∉ E` the part `D ∩ V1` has been built by a run of `G1` of peak
`< c` (`d`), and then `D ∩ V1` non-empty forces `k < |D ∩ V2'| + c` (`f`). -/
structure Sim (G : Dag V) (m : V) (sl : Bool) (c k : ℕ) (D E : Finset V) : Prop where
  sub : ∀ x ∈ D, x ∈ G.verts
  a : E.erase m = rs (W2 G m) D
  c1 : m ∈ E → (rs (W1 G m) D).Nonempty
  b : m ∈ D → m ∈ E
  d : m ∉ E → Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ (rs (W1 G m) D)
  f : m ∉ E → (rs (W1 G m) D).Nonempty → k < (rs (W2 G m) D).card + c

section sim

variable {G : Dag V} {m : V} {sl : Bool} {c k : ℕ} {D E : Finset V}

theorem empty_lt (hpos : 1 ≤ c) : (fun X : Finset V => X.card < c) ∅ := by
  show (∅ : Finset V).card < c
  rw [Finset.card_empty]; omega

/-- Close a simulation step: after the move, arm the threshold pebble `m` as soon as it can be
placed in the threshold game. -/
theorem sim_finish (hG : Wf G) (hc : IsCut G m)
    (hmin : ∀ F, Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ F → m ∉ F)
    (hpos : 1 ≤ c) {D' E0 : Finset V} (hsub : ∀ x ∈ D', x ∈ G.verts) (hk' : D'.card ≤ k)
    (hE0 : TReach (G2 G m) m sl c k E0)
    (ha : E0.erase m = rs (W2 G m) D') (hc1 : m ∈ E0 → (rs (W1 G m) D').Nonempty)
    (hd : m ∉ E0 → (rs (W1 G m) D').card < c →
      Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ (rs (W1 G m) D')) :
    ∃ E', TReach (G2 G m) m sl c k E' ∧ Sim G m sl c k D' E' := by
  have hsplit := card_split (W1 := W1 G m) (W2 := W2 G m)
    (fun x h1 h2 => W1_W2_disjoint hG h1 h2) D'
  by_cases harm : m ∉ E0 ∧ (rs (W1 G m) D').Nonempty ∧ (rs (W2 G m) D').card + c ≤ k
  · obtain ⟨hmE, hne, hcard⟩ := harm
    have hE0card : E0.card = (rs (W2 G m) D').card := by
      rw [← ha, Finset.erase_eq_of_notMem hmE]
    have hpm : (G2 G m).pred m = ∅ := if_pos rfl
    refine ⟨insert m E0, TReach.place hE0 ⟨hc.m_mem, Or.inl rfl⟩ hmE
      (by rw [hpm]; exact Finset.empty_subset _) ?_ (fun _ => by omega), ?_⟩
    · rw [Finset.card_insert_of_notMem hmE]; omega
    · refine ⟨hsub, ?_, fun _ => hne, fun _ => Finset.mem_insert_self _ _,
        fun h => absurd (Finset.mem_insert_self _ _) h,
        fun h => absurd (Finset.mem_insert_self _ _) h⟩
      rw [Finset.erase_insert hmE, ← ha, Finset.erase_eq_of_notMem hmE]
  · refine ⟨E0, hE0, ?_⟩
    have hf : m ∉ E0 → (rs (W1 G m) D').Nonempty → k < (rs (W2 G m) D').card + c := by
      intro h1 h2; by_contra h3; exact harm ⟨h1, h2, by omega⟩
    have hreach : m ∉ E0 →
        Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ (rs (W1 G m) D') := by
      intro h1
      by_cases hne : (rs (W1 G m) D').Nonempty
      · exact hd h1 (by have := hf h1 hne; omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]; exact Reach.refl _ (empty_lt hpos)
    refine ⟨hsub, ha, hc1, ?_, hreach, hf⟩
    intro hmD
    by_contra hmE
    exact hmin _ (hreach hmE) (mem_rs.mpr ⟨hmD, m_W1 hc⟩)

theorem pred_in_E (hG : Wf G) (hc : IsCut G m) {D E : Finset V} {v : V}
    (hS : Sim G m sl c k D E) (hv : v ∈ W2 G m) (hp : G.pred v ⊆ D) :
    (G2 G m).pred v ⊆ E := by
  intro u hu
  rw [G2_pred_of_ne hv.2] at hu
  by_cases hum : u = m
  · rw [hum]; exact hS.b (by rw [← hum]; exact hp hu)
  · have hu2 : u ∈ W2 G m := by
      rcases W2_pred hG hc hv hu with h | h
      · exact absurd h hum
      · exact h
    have : u ∈ rs (W2 G m) D := mem_rs.mpr ⟨hp hu, hu2⟩
    rw [← hS.a] at this
    exact Finset.mem_of_mem_erase this

theorem notin_E (hS : Sim G m sl c k D E) {v : V} (hv : v ∈ W2 G m) (hn : v ∉ D) : v ∉ E := by
  intro h
  have : v ∈ E.erase m := Finset.mem_erase.mpr ⟨hv.2, h⟩
  rw [hS.a] at this
  exact hn (mem_rs.mp this).1

theorem in_E (hS : Sim G m sl c k D E) {u : V} (hu2 : u ∈ W2 G m) (hu : u ∈ D) : u ∈ E := by
  have : u ∈ rs (W2 G m) D := mem_rs.mpr ⟨hu, hu2⟩
  rw [← hS.a] at this
  exact Finset.mem_of_mem_erase this

theorem card_E (hS : Sim G m sl c k D E) :
    E.card = (rs (W2 G m) D).card + (if m ∈ E then 1 else 0) := by
  by_cases hmE : m ∈ E
  · have := Finset.card_erase_add_one hmE
    rw [hS.a] at this
    rw [if_pos hmE]; omega
  · rw [if_neg hmE, ← hS.a, Finset.erase_eq_of_notMem hmE]; rfl

theorem sim_step (hG : Wf G) (hc : IsCut G m)
    (hmin : ∀ F, Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ F → m ∉ F)
    (hpos : 1 ≤ c) {D D' E : Finset V} (hs : Step G sl ∅ D D') (hk' : D'.card ≤ k)
    (hE : TReach (G2 G m) m sl c k E) (hS : Sim G m sl c k D E) :
    ∃ E', TReach (G2 G m) m sl c k E' ∧ Sim G m sl c k D' E' := by
  have hsplit := fun D'' : Finset V => card_split (W1 := W1 G m) (W2 := W2 G m)
    (fun x h1 h2 => W1_W2_disjoint hG h1 h2) D''
  cases hs with
  | place v hv hn hp =>
    have hsubD' : ∀ x ∈ insert v D, x ∈ G.verts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact hS.sub x hx
    rcases cover_W hG hc hv with h1 | h2
    · have hv2 : v ∉ W2 G m := fun h => W1_W2_disjoint hG h1 h
      refine sim_finish hG hc hmin hpos hsubD' hk' hE (E0 := E) ?_ ?_ ?_
      · rw [rs_ins_out hv2]; exact hS.a
      · intro _; rw [rs_ins_in h1]; exact ⟨v, Finset.mem_insert_self _ _⟩
      · intro hmE hcard
        rw [rs_ins_in h1] at hcard ⊢
        refine (hS.d hmE).step (Step.place _ v h1 ?_ ?_) hcard
        · simp [mem_rs, hn]
        · intro u hu; exact mem_rs.mpr ⟨hp hu, W1_pred h1 hu hG⟩
    · have hv1 : v ∉ W1 G m := fun h => W1_W2_disjoint hG h h2
      have hvm : v ≠ m := h2.2
      have hvE : v ∉ E := notin_E hS h2 hn
      have hpredE := pred_in_E hG hc hS h2 hp
      have hcardE : (insert v E).card ≤ k := by
        have h3 := hsplit (insert v D)
        rw [rs_ins_in h2, rs_ins_out hv1] at h3
        have hnv : v ∉ rs (W2 G m) D := fun h => hn (mem_rs.mp h).1
        rw [Finset.card_insert_of_notMem hnv] at h3
        have h4 := card_E hS
        have h5 := Finset.card_insert_le v E
        by_cases hmE : m ∈ E
        · have h6 := Finset.card_pos.mpr (hS.c1 hmE)
          rw [if_pos hmE] at h4; omega
        · rw [if_neg hmE] at h4; omega
      refine sim_finish hG hc hmin hpos hsubD' hk' (TReach.place hE h2.1 hvE hpredE hcardE
        (fun e => absurd e hvm)) (E0 := insert v E) ?_ ?_ ?_
      · rw [Finset.erase_insert_of_ne hvm, hS.a, rs_ins_in h2]
      · intro h
        rw [rs_ins_out hv1]
        rcases Finset.mem_insert.mp h with e | h'
        · exact absurd e.symm hvm
        · exact hS.c1 h'
      · intro h hcard
        rw [rs_ins_out hv1] at hcard ⊢
        exact hS.d (fun hmE => h (Finset.mem_insert_of_mem hmE))
  | remove u hu hk =>
    have hsubD' : ∀ x ∈ D.erase u, x ∈ G.verts := fun x hx =>
      hS.sub x (Finset.mem_of_mem_erase hx)
    rcases cover_W hG hc (hS.sub u hu) with h1 | h2
    · have hu2 : u ∉ W2 G m := fun h => W1_W2_disjoint hG h1 h
      by_cases hemp : rs (W1 G m) (D.erase u) = ∅ ∧ m ∈ E
      · refine sim_finish hG hc hmin hpos hsubD' hk' (TReach.remove hE hemp.2) (E0 := E.erase m)
          ?_ ?_ ?_
        · rw [Finset.erase_idem, hS.a, rs_erase, rs_erase_out hu2]
        · intro h; exact absurd h (Finset.notMem_erase m E)
        · intro _ _; rw [hemp.1]; exact Reach.refl _ (empty_lt hpos)
      · refine sim_finish hG hc hmin hpos hsubD' hk' hE (E0 := E) ?_ ?_ ?_
        · rw [hS.a, rs_erase, rs_erase_out hu2]
        · intro hmE
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact hemp ⟨hne, hmE⟩
        · intro hmE hcard
          rw [rs_erase] at hcard ⊢
          have hu1 : u ∈ rs (W1 G m) D := mem_rs.mpr ⟨hu, h1⟩
          exact (hS.d hmE).step (Step.remove _ u hu1 (Finset.notMem_empty u)) hcard
    · have hu1 : u ∉ W1 G m := fun h => W1_W2_disjoint hG h h2
      have huE : u ∈ E := in_E hS h2 hu
      have hmu : m ≠ u := fun e => h2.2 e.symm
      refine sim_finish hG hc hmin hpos hsubD' hk' (TReach.remove hE huE) (E0 := E.erase u)
        ?_ ?_ ?_
      · rw [Finset.erase_right_comm, hS.a, rs_erase]
      · intro hm
        rw [rs_erase, rs_erase_out hu1]
        exact hS.c1 (Finset.mem_of_mem_erase hm)
      · intro hm hcard
        rw [rs_erase, rs_erase_out hu1] at hcard ⊢
        exact hS.d (fun h => hm (Finset.mem_erase.mpr ⟨hmu, h⟩))
  | slide u v hsl hv hn hu hp hk =>
    have huD : u ∈ D := hp hu
    have hsubD' : ∀ x ∈ insert v (D.erase u), x ∈ G.verts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact hS.sub x (Finset.mem_of_mem_erase hx)
    rcases cover_W hG hc hv with h1 | h2
    · have hu1 : u ∈ W1 G m := W1_pred h1 hu hG
      have hv2 : v ∉ W2 G m := fun h => W1_W2_disjoint hG h1 h
      have hu2 : u ∉ W2 G m := fun h => W1_W2_disjoint hG hu1 h
      refine sim_finish hG hc hmin hpos hsubD' hk' hE (E0 := E) ?_ ?_ ?_
      · rw [rs_ins_out hv2, rs_erase, rs_erase_out hu2]; exact hS.a
      · intro _; rw [rs_ins_in h1]; exact ⟨v, Finset.mem_insert_self _ _⟩
      · intro hmE hcard
        rw [rs_ins_in h1, rs_erase] at hcard ⊢
        have hu1' : u ∈ rs (W1 G m) D := mem_rs.mpr ⟨huD, hu1⟩
        refine (hS.d hmE).step (Step.slide _ u v hsl h1 ?_ hu ?_ (Finset.notMem_empty u)) hcard
        · simp [mem_rs, hn]
        · intro x hx; exact mem_rs.mpr ⟨hp hx, W1_pred h1 hx hG⟩
    · have hv1 : v ∉ W1 G m := fun h => W1_W2_disjoint hG h h2
      have hvm : v ≠ m := h2.2
      have hvE : v ∉ E := notin_E hS h2 hn
      have hpredE := pred_in_E hG hc hS h2 hp
      have hnv : v ∉ rs (W2 G m) D := fun h => hn (mem_rs.mp h).1
      by_cases hum : u = m
      · have hmD : m ∈ D := by rw [← hum]; exact huD
        have hmE : m ∈ E := hS.b hmD
        have hS1 : rs (W1 G m) (insert v (D.erase u)) = (rs (W1 G m) D).erase m := by
          rw [rs_ins_out hv1, rs_erase, hum]
        have hS2 : rs (W2 G m) (insert v (D.erase u)) = insert v (rs (W2 G m) D) := by
          rw [rs_ins_in h2, rs_erase, hum, rs_erase_out not_m_W2]
        by_cases hemp : (rs (W1 G m) D).erase m = ∅
        · have hum' : m ∈ (G2 G m).pred v := by
            rw [G2_pred_of_ne hvm, ← hum]; exact hu
          have hT := TReach.slide hsl hE h2.1 hvE hum' hpredE
          refine sim_finish hG hc hmin hpos hsubD' hk' hT (E0 := insert v (E.erase m)) ?_ ?_ ?_
          · rw [Finset.erase_insert_of_ne hvm, Finset.erase_idem, hS2, hS.a]
          · intro h
            rcases Finset.mem_insert.mp h with e | h'
            · exact absurd e.symm hvm
            · exact absurd h' (Finset.notMem_erase m E)
          · intro _ _
            rw [hS1, hemp]; exact Reach.refl _ (empty_lt hpos)
        · have hcardE : (insert v E).card ≤ k := by
            have h3 := hsplit (insert v (D.erase u))
            rw [hS1, hS2, Finset.card_insert_of_notMem hnv] at h3
            have h4 := card_E hS
            rw [if_pos hmE] at h4
            have h5 := Finset.card_insert_le v E
            have h6 : 0 < ((rs (W1 G m) D).erase m).card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
            omega
          have hT := TReach.place hE h2.1 hvE hpredE hcardE (fun e => absurd e hvm)
          refine sim_finish hG hc hmin hpos hsubD' hk' hT (E0 := insert v E) ?_ ?_ ?_
          · rw [Finset.erase_insert_of_ne hvm, hS.a, hS2]
          · intro _; rw [hS1]; exact Finset.nonempty_iff_ne_empty.mpr hemp
          · intro h; exact absurd (Finset.mem_insert_of_mem hmE) h
      · have hu2 : u ∈ W2 G m := by
          have hu' : u ∈ G.pred v := hu
          rcases W2_pred hG hc h2 hu' with h | h
          · exact absurd h hum
          · exact h
        have hu1 : u ∉ W1 G m := fun h => W1_W2_disjoint hG h hu2
        have huE : u ∈ E := in_E hS hu2 huD
        have hu' : u ∈ (G2 G m).pred v := by rw [G2_pred_of_ne hvm]; exact hu
        have hT := TReach.slide hsl hE h2.1 hvE hu' hpredE
        have hS1 : rs (W1 G m) (insert v (D.erase u)) = rs (W1 G m) D := by
          rw [rs_ins_out hv1, rs_erase, rs_erase_out hu1]
        have hS2 : rs (W2 G m) (insert v (D.erase u)) = insert v ((rs (W2 G m) D).erase u) := by
          rw [rs_ins_in h2, rs_erase]
        refine sim_finish hG hc hmin hpos hsubD' hk' hT (E0 := insert v (E.erase u)) ?_ ?_ ?_
        · rw [Finset.erase_insert_of_ne hvm, Finset.erase_right_comm, hS.a, hS2]
        · intro h
          rw [hS1]
          rcases Finset.mem_insert.mp h with e | h'
          · exact absurd e.symm hvm
          · exact hS.c1 (Finset.mem_of_mem_erase h')
        · intro h hcard
          rw [hS1] at hcard ⊢
          exact hS.d (fun hmE => h (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun e => hum e.symm, hmE⟩)))

theorem sim_run (hG : Wf G) (hc : IsCut G m)
    (hmin : ∀ F, Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ F → m ∉ F)
    (hpos : 1 ≤ c) {D : Finset V} (h : Reach G sl ∅ (fun X : Finset V => X.card ≤ k) ∅ D) :
    ∃ E, TReach (G2 G m) m sl c k E ∧ Sim G m sl c k D E := by
  induction h with
  | refl hX =>
    refine ⟨∅, TReach.init, ?_⟩
    exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), by simp [rs_empty],
      fun h => absurd h (Finset.notMem_empty m), fun h => absurd h (Finset.notMem_empty m),
      fun _ => by rw [rs_empty]; exact Reach.refl _ (empty_lt hpos),
      fun _ h => by rw [rs_empty] at h; exact absurd h (by simp)⟩
  | @step D E' hr hs hE ih =>
    obtain ⟨E, hTE, hSim⟩ := ih
    exact sim_step hG hc hmin hpos hs hE hTE hSim

end sim

/-! ### Theorem 1 -/

/-- **Theorem 1 (series reduction).** For a cut vertex `m` of a single-sink DAG `G`, with
`c = p(G1)`: `G` can be pebbled at the sink with peak at most `k` iff `c ≤ k` and the threshold
game on `G2` (the source `m` re-placeable only when `|C| + c ≤ k`) reaches the sink with peak at
most `k`. Both conventions (`sl`). -/
theorem series_reduction {G : Dag V} {m : V} (hG : SingleSink G) (hc : IsCut G m) (sl : Bool)
    (k : ℕ) :
    Feasible G sl k ↔ pebblingNumber (G1 G m) sl ≤ k ∧
      TFeasible (G2 G m) m sl (pebblingNumber (G1 G m) sl) k := by
  have hms : Relation.TransGen G.R m G.sink := (hG.anc m hc.m_mem).resolve_left hc.m_ne
  have hs1 : (G1 G m).sink ∈ (G1 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hW1 : Wf (G1 G m) := hG.toWf.restr (restr1 hG.toWf) (fun v hv => hv.1)
  obtain ⟨k1, hk1⟩ := hW1.exists_feasible hs1 sl
  have hmem : Feasible (G1 G m) sl (pebblingNumber (G1 G m) sl) :=
    Nat.sInf_mem (s := {k | Feasible (G1 G m) sl k}) ⟨k1, hk1⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = pebblingNumber (G1 G m) sl := ⟨_, rfl⟩
  rw [← hcdef] at hmem ⊢
  have hpos : 1 ≤ c := by
    obtain ⟨D, hD, hr⟩ := hmem
    have h1 : D.card ≤ c := hr.start_P.2
    have h2 : 0 < D.card := Finset.card_pos.mpr ⟨_, hD⟩
    omega
  have hmin : ∀ F, Reach (G1 G m) sl ∅ (fun X : Finset V => X.card < c) ∅ F → m ∉ F := by
    intro F hr hmF
    have hf : Feasible (G1 G m) sl (c - 1) := ⟨F, hmF, hr.mono (fun X (hX : X.card < c) => (by show X.card ≤ c - 1; omega))⟩
    have h1 : pebblingNumber (G1 G m) sl ≤ c - 1 := Nat.sInf_le hf
    omega
  constructor
  · intro hF
    obtain ⟨D, hD, hr⟩ := hF
    have h1 : Feasible (G1 G m) sl k := (sandwich_lower hG hc ⟨D, hD, hr⟩).1
    have h2 : pebblingNumber (G1 G m) sl ≤ k := Nat.sInf_le h1
    refine ⟨by omega, ?_⟩
    obtain ⟨E, hTE, hSim⟩ := sim_run hG.toWf hc hmin hpos hr
    refine ⟨E, ?_, hTE⟩
    have hsink : G.sink ∈ W2 G m := ⟨⟨hG.sink_mem, Or.inr hms⟩, fun e => hc.m_ne e.symm⟩
    have : G.sink ∈ rs (W2 G m) D := mem_rs.mpr ⟨hD, hsink⟩
    rw [← hSim.a] at this
    exact Finset.mem_of_mem_erase this
  · rintro ⟨_, D, hD, hT⟩
    exact ⟨D, hD, treach_to_reach hG.toWf hc hmem hT⟩

/-- The pebbling number of `G` is the least `k` with `p(G1) ≤ k` for which the threshold game on
`G2` reaches the sink. -/
theorem pebblingNumber_eq_threshold {G : Dag V} {m : V} (hG : SingleSink G) (hc : IsCut G m)
    (sl : Bool) :
    pebblingNumber G sl = sInf {k | pebblingNumber (G1 G m) sl ≤ k ∧
      TFeasible (G2 G m) m sl (pebblingNumber (G1 G m) sl) k} := by
  unfold pebblingNumber
  congr 1
  ext k
  exact series_reduction hG hc sl k

/-- Replacement: the pebbling number of `G1 · G2` depends on `G1` only through `p(G1)`. -/
theorem series_replacement {G G' : Dag V} {m m' : V} (hG : SingleSink G) (hc : IsCut G m)
    (hG' : SingleSink G') (hc' : IsCut G' m') (sl : Bool) (h2 : G2 G m = G2 G' m')
    (hm : m = m') (h1 : pebblingNumber (G1 G m) sl = pebblingNumber (G1 G' m') sl) (k : ℕ) :
    Feasible G sl k ↔ Feasible G' sl k := by
  subst hm
  rw [series_reduction hG hc, series_reduction hG' hc', h2, h1]

end Formal.Stats.SPPebbling
