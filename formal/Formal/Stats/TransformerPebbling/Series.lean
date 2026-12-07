import Formal.Stats.TransformerPebbling.Restrict

/-!
# Result 1: the series sandwich at a cut vertex (Lemma A, Lemma A')

Hypotheses on the DAG: predecessors lie in the vertex set, finitely many vertices, a rank
function strictly increasing along edges (acyclicity), and every vertex is the sink or an
ancestor of it (single sink). A cut vertex `m` is as in the manuscript.
-/

namespace Formal.Stats.TransformerPebbling

open Dag

variable {V : Type*} [DecidableEq V]

namespace Dag

/-- Edge relation: `u` is an immediate predecessor of `v`. -/
def R (G : Dag V) (u v : V) : Prop := u ∈ G.pred v

/-- A finite acyclic DAG whose predecessors lie in its vertex set. -/
structure Wf (G : Dag V) : Prop where
  pred_mem : ∀ v ∈ G.verts, ∀ u ∈ G.pred v, u ∈ G.verts
  rank : ∃ r : V → ℕ, ∀ v ∈ G.verts, ∀ u ∈ G.pred v, r u < r v
  finite : G.verts.Finite

/-- A single-sink DAG: every vertex is the sink or an ancestor of it. -/
structure SingleSink (G : Dag V) : Prop extends Wf G where
  sink_mem : G.sink ∈ G.verts
  anc : ∀ v ∈ G.verts, v = G.sink ∨ Relation.TransGen G.R v G.sink

/-- Cut vertex (manuscript, Setting). -/
structure IsCut (G : Dag V) (m : V) : Prop where
  m_mem : m ∈ G.verts
  m_ne : m ≠ G.sink
  cover : ∀ v ∈ G.verts, v = m ∨ Relation.TransGen G.R v m ∨ Relation.TransGen G.R m v
  nocross : ∀ u v, Relation.TransGen G.R u m → Relation.TransGen G.R m v → u ∉ G.pred v

/-- `G1 = G[V1]`, `V1 = {m} ∪ anc(m)`, sink `m`. -/
def G1 (G : Dag V) (m : V) : Dag V :=
  ⟨{v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R v m)}, G.pred, m⟩

/-- `G2 = G[V2]`, `V2 = {m} ∪ desc(m)`, with `m` read as an ordinary source. -/
def G2 (G : Dag V) (m : V) : Dag V :=
  ⟨{v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R m v)},
    fun v => if v = m then ∅ else G.pred v, G.sink⟩

theorem Wf.rank_lt {G : Dag V} (hW : Wf G) {r : V → ℕ}
    (hr : ∀ v ∈ G.verts, ∀ u ∈ G.pred v, r u < r v) {u v : V} (hv : v ∈ G.verts)
    (h : Relation.TransGen G.R u v) : r u < r v := by
  induction h with
  | single hab => exact hr _ hv _ hab
  | tail hab hbc ih =>
    have hb : _ ∈ G.verts := hW.pred_mem _ hv _ hbc
    exact (ih hb).trans (hr _ hv _ hbc)

theorem Wf.no_cycle {G : Dag V} (hW : Wf G) {v : V} (hv : v ∈ G.verts)
    (h : Relation.TransGen G.R v v) : False := by
  obtain ⟨r, hr⟩ := hW.rank
  exact lt_irrefl _ (hW.rank_lt hr hv h)

theorem restr1 {G : Dag V} {m : V} (hW : Wf G) :
    IsRestr G (G1 G m) {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R v m)} := by
  refine ⟨rfl, fun w _ => Finset.Subset.refl _, ?_, fun w _ u hu => Or.inl hu⟩
  rintro w ⟨hw, hwm⟩ u hu
  refine ⟨hW.pred_mem w hw u hu, Or.inr ?_⟩
  rcases hwm with rfl | h
  · exact Relation.TransGen.single hu
  · exact Relation.TransGen.head hu h

theorem restr2 {G : Dag V} {m : V} (hW : Wf G) (hc : IsCut G m) :
    IsRestr G (G2 G m) {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R m v)} := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro w _
    show (if w = m then ∅ else G.pred w) ⊆ G.pred w
    split_ifs
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _
  · rintro w ⟨hw, hwm⟩ u hu
    change u ∈ (if w = m then ∅ else G.pred w) at hu
    by_cases hwm' : w = m
    · simp [hwm'] at hu
    · rw [if_neg hwm'] at hu
      have hmw : Relation.TransGen G.R m w := hwm.resolve_left hwm'
      have hu' := hW.pred_mem w hw u hu
      refine ⟨hu', ?_⟩
      rcases hc.cover u hu' with h | h | h
      · exact Or.inl h
      · exact absurd hu (hc.nocross u w h hmw)
      · exact Or.inr h
  · rintro w ⟨hw, hwm⟩ u hu
    by_cases hwm' : w = m
    · right
      subst hwm'
      rintro ⟨hu', h | h⟩
      · subst h; exact hW.no_cycle hw (Relation.TransGen.single hu)
      · exact hW.no_cycle hw (Relation.TransGen.tail h hu)
    · left
      show u ∈ (if w = m then ∅ else G.pred w)
      rw [if_neg hwm']; exact hu


/-- In a finite acyclic DAG, all vertices can be pebbled (and kept) starting from any
configuration inside the vertex set, with at most `|verts|` pebbles. -/
theorem Wf.reach_all {G : Dag V} (hW : Wf G) (sl : Bool) (keep : Finset V) (C0 : Finset V)
    (hC0 : ∀ x ∈ C0, x ∈ G.verts) :
    ∃ D : Finset V, (∀ v ∈ G.verts, v ∈ D) ∧
      Reach G sl keep (fun X : Finset V => X.card ≤ hW.finite.toFinset.card) C0 D := by
  obtain ⟨r, hr⟩ := hW.rank
  set F := hW.finite.toFinset with hF
  have hFm : ∀ x, x ∈ F ↔ x ∈ G.verts := fun x => by simp [hF]
  have hcard : ∀ X : Finset V, X ⊆ F → X.card ≤ F.card := fun X h => Finset.card_le_card h
  have hC0F : C0 ⊆ F := fun x hx => (hFm x).mpr (hC0 x hx)
  have A : ∀ n, Reach G sl keep (fun X : Finset V => X.card ≤ F.card) C0
      (C0 ∪ F.filter (fun v => r v < n)) := by
    intro n
    induction n with
    | zero =>
      refine (Reach.refl C0 (hcard _ hC0F)).cast ?_
      ext x; simp
    | succ n ih =>
      have inner : ∀ W : Finset V, W ⊆ F.filter (fun v => r v = n) →
          Reach G sl keep (fun X : Finset V => X.card ≤ F.card) C0
            (C0 ∪ F.filter (fun v => r v < n) ∪ W) := by
        intro W
        induction W using Finset.induction_on with
        | empty => intro _; simpa using ih
        | insert a W ha ihW =>
          intro hsub
          have hrec := ihW (fun x hx => hsub (Finset.mem_insert_of_mem hx))
          have haF := hsub (Finset.mem_insert_self _ _)
          simp only [Finset.mem_filter] at haF
          by_cases hin : a ∈ C0 ∪ F.filter (fun v => r v < n) ∪ W
          · refine hrec.cast ?_
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter] at hin ⊢
            by_cases hxa : x = a
            · subst hxa; tauto
            · tauto
          · have hav : a ∈ G.verts := (hFm a).mp haF.1
            have := hrec.place hav hin (by
                intro u hu
                have huv : u ∈ G.verts := hW.pred_mem a hav u hu
                have : r u < n := haF.2 ▸ hr a hav u hu
                simp only [Finset.mem_union, Finset.mem_filter]
                exact Or.inl (Or.inr ⟨(hFm u).mpr huv, this⟩))
              (by
                apply hcard
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hx
                rcases hx with rfl | (h | h) | h
                · exact haF.1
                · exact hC0F h
                · exact h.1
                · exact (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem h))).1)
            refine this.cast ?_
            ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      have := inner (F.filter (fun v => r v = n)) (Finset.Subset.refl _)
      refine this.cast ?_
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by omega⟩
        · exact Or.inr ⟨h.1, by omega⟩
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h.2 with h2 | h2
          · exact Or.inl (Or.inr ⟨h.1, h2⟩)
          · exact Or.inr ⟨h.1, h2⟩
  refine ⟨C0 ∪ F.filter (fun v => r v < F.sup r + 1), ?_, A _⟩
  intro v hv
  have hvF := (hFm v).mpr hv
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvF, Nat.lt_succ_of_le (Finset.le_sup (f := r) hvF)⟩)

theorem Wf.exists_feasible {G : Dag V} (hW : Wf G) (hs : G.sink ∈ G.verts) (sl : Bool) :
    ∃ k, Feasible G sl k := by
  obtain ⟨D, hD, hr⟩ := hW.reach_all sl ∅ ∅ (fun x hx => absurd hx (Finset.notMem_empty x))
  exact ⟨_, D, hD _ hs, hr⟩

theorem Wf.exists_feasiblePin {G : Dag V} (hW : Wf G) (hs : G.sink ∈ G.verts) {m : V}
    (hm : m ∈ G.verts) (sl : Bool) : ∃ k, FeasiblePin G sl m k := by
  obtain ⟨D, hD, hr⟩ := hW.reach_all sl {m} {m} (by simpa using hm)
  exact ⟨_, D, hD _ hs, hr⟩


theorem Step.lift1 {G : Dag V} {m : V} {sl : Bool} {keep C C' : Finset V}
    (h : Step (G1 G m) sl keep C C') : Step G sl keep C C' := by
  cases h with
  | place v hv hn hp => exact Step.place C v hv.1 hn hp
  | remove u hu hk => exact Step.remove C u hu hk
  | slide u v hs hv hn hu hp hk => exact Step.slide C u v hs hv.1 hn hu hp hk

theorem Reach.lift1 {G : Dag V} {m : V} {sl : Bool} {keep : Finset V} {P : Finset V → Prop}
    {C D : Finset V} (h : Reach (G1 G m) sl keep P C D) : Reach G sl keep P C D := by
  induction h with
  | refl hC => exact Reach.refl _ hC
  | step _ hs hE ih => exact ih.step hs.lift1 hE

theorem Step.lift2 {G : Dag V} {m : V} {sl : Bool} {C C' : Finset V} (hm : m ∈ C)
    (h : Step (G2 G m) sl {m} C C') : Step G sl ∅ C C' := by
  cases h with
  | place v hv hn hp =>
    have hvm : v ≠ m := fun e => hn (e ▸ hm)
    have hp' : G.pred v ⊆ C := by
      have : (G2 G m).pred v = G.pred v := if_neg hvm
      rw [← this]; exact hp
    exact Step.place C v hv.1 hn hp'
  | remove u hu hk =>
    exact Step.remove C u hu (Finset.notMem_empty u)
  | slide u v hs hv hn hu hp hk =>
    have hvm : v ≠ m := fun e => hn (e ▸ hm)
    have hE : (G2 G m).pred v = G.pred v := if_neg hvm
    exact Step.slide C u v hs hv.1 hn (hE ▸ hu) (hE ▸ hp) (Finset.notMem_empty u)

theorem Reach.lift2 {G : Dag V} {m : V} {sl : Bool} {P : Finset V → Prop} {D : Finset V}
    (h : Reach (G2 G m) sl {m} P {m} D) : Reach G sl ∅ P {m} D := by
  induction h with
  | refl hC => exact Reach.refl _ hC
  | @step D E hr hs hE ih =>
    have hm : m ∈ D := hr.keep_sub (by simp) (Finset.mem_singleton_self m)
    exact ih.step (hs.lift2 hm) hE

/-- Lower bounds of Result 1: a run of `G` restricts to runs of `G1` and `G2`
(Lemma A with `W = V1` after truncation at the first pebbling of `m`; Lemma A' with `W = V2`). -/
theorem sandwich_lower {G : Dag V} {m : V} (hG : SingleSink G) (hc : IsCut G m) {sl : Bool}
    {k : ℕ} (h : Feasible G sl k) : Feasible (G1 G m) sl k ∧ Feasible (G2 G m) sl k := by
  obtain ⟨D, hD, hr⟩ := h
  have hms : Relation.TransGen G.R m G.sink :=
    (hG.anc m hc.m_mem).resolve_left hc.m_ne
  have hsV2 : G.sink ∈ (G2 G m).verts :=
    ⟨hG.sink_mem, Or.inr hms⟩
  constructor
  · obtain ⟨E, hE, hrE⟩ := hr.ever_anc hD hms
    have := hrE.restrict (restr1 (m := m) hG.toWf) (P' := fun X : Finset V => X.card ≤ k)
      (fun X hX => le_trans (card_rs_le _ _) hX)
    rw [rs_empty] at this
    exact ⟨rs {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R v m)} E,
      mem_rs.mpr ⟨hE, hc.m_mem, Or.inl rfl⟩, this⟩
  · have := hr.restrict (restr2 hG.toWf hc) (P' := fun X : Finset V => X.card ≤ k)
      (fun X hX => le_trans (card_rs_le _ _) hX)
    rw [rs_empty] at this
    exact ⟨rs {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R m v)} D, mem_rs.mpr ⟨hD, hsV2⟩, this⟩

/-- Upper bound of Result 1: run `G1` to `m`, discard everything else, then follow a pinned run
of `G2` from `{m}`. -/
theorem sandwich_upper {G : Dag V} {m : V} {sl : Bool} {k1 k2 : ℕ}
    (h1 : Feasible (G1 G m) sl k1) (h2 : FeasiblePin (G2 G m) sl m k2) :
    Feasible G sl (max k1 k2) := by
  obtain ⟨D1, hD1, hr1⟩ := h1
  obtain ⟨D2, hD2, hr2⟩ := h2
  have hm : m ∈ D1 := hD1
  have ra := (hr1.lift1).mono (P := fun X : Finset V => X.card ≤ k1)
    (Q := fun X : Finset V => X.card ≤ max k1 k2) (fun X hX => le_trans hX (le_max_left _ _))
  have rb := ra.remove_sub (fun X Y hYX hX => le_trans (Finset.card_le_card hYX) hX)
    (D1.erase m) (Finset.erase_subset _ _) (fun u _ => Finset.notMem_empty u)
  have e : D1 \ D1.erase m = {m} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx'⟩; by_contra hne; exact hx' ⟨hne, hx⟩
    · rintro rfl; exact ⟨hm, fun h => h.1 rfl⟩
  rw [e] at rb
  have rc := (hr2.lift2).mono (P := fun X : Finset V => X.card ≤ k2)
    (Q := fun X : Finset V => X.card ≤ max k1 k2) (fun X hX => le_trans hX (le_max_right _ _))
  exact ⟨D2, hD2, rb.trans rc⟩


theorem Wf.restr {G G' : Dag V} {W : Set V} (hW : Wf G) (hR : IsRestr G G' W) (hsub : W ⊆ G.verts) :
    Wf G' := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv u hu
    rw [hR.verts_eq] at hv ⊢
    exact hR.pred_mem v hv u hu
  · obtain ⟨r, hr⟩ := hW.rank
    refine ⟨r, fun v hv u hu => hr v ?_ u (hR.pred_sub v ?_ hu)⟩
    · rw [hR.verts_eq] at hv; exact hsub hv
    · rw [hR.verts_eq] at hv; exact hv
  · rw [hR.verts_eq]; exact hW.finite.subset hsub

/-- Result 1 (series sandwich) in both conventions: for a cut vertex `m` of a single-sink DAG,
`max (p(G1), p(G2)) ≤ p(G) ≤ max (p(G1), p_pin(G2; m))`. -/
theorem series_sandwich {G : Dag V} {m : V} (hG : SingleSink G) (hc : IsCut G m) (sl : Bool) :
    max (pebblingNumber (G1 G m) sl) (pebblingNumber (G2 G m) sl) ≤ pebblingNumber G sl ∧
      pebblingNumber G sl ≤ max (pebblingNumber (G1 G m) sl) (pinnedNumber (G2 G m) sl m) := by
  have hms : Relation.TransGen G.R m G.sink := (hG.anc m hc.m_mem).resolve_left hc.m_ne
  have hs1 : (G1 G m).sink ∈ (G1 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hs2 : (G2 G m).sink ∈ (G2 G m).verts := ⟨hG.sink_mem, Or.inr hms⟩
  have hm2 : m ∈ (G2 G m).verts := ⟨hc.m_mem, Or.inl rfl⟩
  have hW1 : Wf (G1 G m) := hG.toWf.restr (restr1 hG.toWf) (fun v hv => hv.1)
  have hW2 : Wf (G2 G m) := hG.toWf.restr (restr2 hG.toWf hc) (fun v hv => hv.1)
  obtain ⟨kG, hkG⟩ := hG.toWf.exists_feasible hG.sink_mem sl
  have hmemG : Feasible G sl (pebblingNumber G sl) := Nat.sInf_mem (s := {k | Feasible G sl k}) ⟨kG, hkG⟩
  obtain ⟨k1, hk1⟩ := hW1.exists_feasible hs1 sl
  obtain ⟨k2, hk2⟩ := hW2.exists_feasiblePin hs2 hm2 sl
  have hm1 : Feasible (G1 G m) sl (pebblingNumber (G1 G m) sl) := Nat.sInf_mem (s := {k | Feasible (G1 G m) sl k}) ⟨k1, hk1⟩
  have hmp : FeasiblePin (G2 G m) sl m (pinnedNumber (G2 G m) sl m) := Nat.sInf_mem (s := {k | FeasiblePin (G2 G m) sl m k}) ⟨k2, hk2⟩
  obtain ⟨l1, l2⟩ := sandwich_lower hG hc hmemG
  refine ⟨max_le (Nat.sInf_le l1) (Nat.sInf_le l2), Nat.sInf_le ?_⟩
  exact sandwich_upper hm1 hmp


/-- Lemma A (restriction): a run of `G` restricted to a predecessor-closed set `W` is a run of
`G[W]` (consecutive equal restrictions are merged), with `|C ∩ W| ≤ |C|` along the way. -/
theorem lemmaA {G : Dag V} {W : Set V} (hW : ∀ w ∈ W, ∀ u ∈ G.pred w, u ∈ W) (s : V)
    {sl : Bool} {keep : Finset V} {P P' : Finset V → Prop} {C D : Finset V}
    (h : Reach G sl keep P C D) (hP : ∀ E, P E → P' (rs W E)) :
    Reach ⟨W, G.pred, s⟩ sl keep P' (rs W C) (rs W D) :=
  Reach.restrict (G := G) (G' := ⟨W, G.pred, s⟩) (W := W)
    (show IsRestr G ⟨W, G.pred, s⟩ W from ⟨rfl, fun w _ => Finset.Subset.refl _,
      fun w hw u hu => hW w hw u hu, fun w _ u hu => Or.inl hu⟩) h hP

/-- Lemma A' (restriction to `V2`): for a cut vertex `m`, a run of `G` restricts to a run of
`G2` (in which `m` is a source). -/
theorem lemmaA' {G : Dag V} {m : V} (hG : Wf G) (hc : IsCut G m) {sl : Bool}
    {keep : Finset V} {P P' : Finset V → Prop} {C D : Finset V}
    (h : Reach G sl keep P C D)
    (hP : ∀ E, P E → P' (rs {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R m v)} E)) :
    Reach (G2 G m) sl keep P'
      (rs {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R m v)} C)
      (rs {v | v ∈ G.verts ∧ (v = m ∨ Relation.TransGen G.R m v)} D) :=
  h.restrict (restr2 hG hc) hP

end Dag

end Formal.Stats.TransformerPebbling
