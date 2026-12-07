import Formal.Stats.TransformerPebbling.CensusFinal
import Formal.Stats.TransformerPebbling.CensusGlueData

/-!
# Result 5, completeness of the census

Two-terminal series-parallel DAGs are built from single edges by series and parallel composition
(`Term`). A *realization* of a term is a labelled two-terminal graph (`TG`: vertices `0, …, n - 1`,
source `s`, sink `t`, edge list) that is a glueing (`Glue`) of realizations of its two parts: series
identifies the sink of the first part with the source of the second, parallel identifies both terminals;
the glueing is given by injections `f`, `g` of the parts that cover the result, overlap exactly in the
identified vertices, and carry the edges of the parts onto the edges of the result (parallel edges
collapse, as in `solved/dag_pebbling.py`). Any labelling of the result is allowed.

`census_complete`: every realization of a term with at most nine leaves is isomorphic (terminal
preserving) to a census graph that has at most as many edges as the term has leaves. The proof is an
induction on terms. It needs (a) `glue_unique`, two glueings of the same pair of graphs are isomorphic,
(b) `glue_congr`, glueing is invariant under replacing a part by an isomorphic graph, and (c) the finite
closure check `table_ok` (kernel evaluated): the series and the parallel glueing of every two census graphs
with at most nine edges in total is, by an explicit witness, a census graph.
-/

set_option Elab.async false

namespace Formal.Stats.TransformerPebbling.Complete

open Census CensusData CensusGlueData

/-- A labelled two-terminal graph on the vertices `0, …, n - 1`. -/
structure TG where
  n : ℕ
  s : ℕ
  t : ℕ
  E : List (ℕ × ℕ)

/-- Terminals and edges lie in the vertex set. -/
def TG.WF (G : TG) : Prop := G.s < G.n ∧ G.t < G.n ∧ ∀ e ∈ G.E, e.1 < G.n ∧ e.2 < G.n

/-- Terminal-preserving isomorphism `C → G`. -/
def Iso (C G : TG) : Prop :=
  ∃ φ : ℕ → ℕ, (∀ x < C.n, φ x < G.n) ∧ (∀ x < C.n, ∀ y < C.n, φ x = φ y → x = y) ∧
    (∀ z < G.n, ∃ x < C.n, φ x = z) ∧ φ C.s = G.s ∧ φ C.t = G.t ∧
    ∀ u < C.n, ∀ v < C.n, ((u, v) ∈ C.E ↔ (φ u, φ v) ∈ G.E)

/-- The identification of vertices of `A` and `B`: series (`sr = true`) glues the sink of `A` to the
source of `B`; parallel glues sources together and sinks together. -/
def Ib (sr : Bool) (A B : TG) (x y : ℕ) : Bool :=
  if sr then decide (x = A.t) && decide (y = B.s)
  else (decide (x = A.s) && decide (y = B.s)) || (decide (x = A.t) && decide (y = B.t))

/-- `G` is the series (`sr = true`) or parallel glueing of `A` and `B` along `f`, `g`. -/
structure Glue (sr : Bool) (A B G : TG) (f g : ℕ → ℕ) : Prop where
  fG : ∀ x < A.n, f x < G.n
  gG : ∀ y < B.n, g y < G.n
  fi : ∀ x < A.n, ∀ x' < A.n, f x = f x' → x = x'
  gi : ∀ y < B.n, ∀ y' < B.n, g y = g y' → y = y'
  cov : ∀ z < G.n, (∃ x < A.n, f x = z) ∨ ∃ y < B.n, g y = z
  iden : ∀ x < A.n, ∀ y < B.n, (f x = g y ↔ Ib sr A B x y = true)
  edge : ∀ a b, (a, b) ∈ G.E ↔
    (∃ x y, (x, y) ∈ A.E ∧ f x = a ∧ f y = b) ∨ (∃ x y, (x, y) ∈ B.E ∧ g x = a ∧ g y = b)
  src : G.s = f A.s
  snk : G.t = if sr then g B.t else f A.t

open Classical in
/-- The map between two glueings of the same pair. -/
noncomputable def phiOf (A B : TG) (f g f' g' : ℕ → ℕ) (z : ℕ) : ℕ :=
  if h : ∃ x, x < A.n ∧ f x = z then f' (Classical.choose h)
  else if h2 : ∃ y, y < B.n ∧ g y = z then g' (Classical.choose h2) else 0

section unique

variable {sr : Bool} {A B C G : TG} {f g f' g' : ℕ → ℕ}

theorem phi_f (h : Glue sr A B C f g) {x : ℕ} (hx : x < A.n) :
    phiOf A B f g f' g' (f x) = f' x := by
  have hex : ∃ x', x' < A.n ∧ f x' = f x := ⟨x, hx, rfl⟩
  unfold phiOf
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [h.fi _ h1 x hx h2]

theorem phi_g (h : Glue sr A B C f g) (h' : Glue sr A B G f' g') {y : ℕ} (hy : y < B.n) :
    phiOf A B f g f' g' (g y) = g' y := by
  by_cases hc : ∃ x, x < A.n ∧ f x = g y
  · obtain ⟨x, hx, e⟩ := hc
    have hI := (h.iden x hx y hy).1 e
    have e' := (h'.iden x hx y hy).2 hI
    rw [← e, phi_f h hx]; exact e'
  · have hex : ∃ y', y' < B.n ∧ g y' = g y := ⟨y, hy, rfl⟩
    unfold phiOf
    rw [dif_neg hc, dif_pos hex]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rw [h.gi _ h1 y hy h2]

theorem glue_unique (hA : A.WF) (hB : B.WF) (h : Glue sr A B C f g) (h' : Glue sr A B G f' g') :
    Iso C G := by
  set φ := phiOf A B f g f' g' with hφ
  have hf : ∀ x < A.n, φ (f x) = f' x := fun x hx => phi_f h hx
  have hg : ∀ y < B.n, φ (g y) = g' y := fun y hy => phi_g h h' hy
  have into : ∀ z < C.n, φ z < G.n := by
    intro z hz
    rcases h.cov z hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hf x hx]; exact h'.fG x hx
    · rw [hg y hy]; exact h'.gG y hy
  have inj : ∀ z1 < C.n, ∀ z2 < C.n, φ z1 = φ z2 → z1 = z2 := by
    intro z1 h1 z2 h2 e
    rcases h.cov z1 h1 with ⟨x1, hx1, rfl⟩ | ⟨y1, hy1, rfl⟩ <;>
      rcases h.cov z2 h2 with ⟨x2, hx2, rfl⟩ | ⟨y2, hy2, rfl⟩
    · rw [hf x1 hx1, hf x2 hx2] at e; rw [h'.fi _ hx1 _ hx2 e]
    · rw [hf x1 hx1, hg y2 hy2] at e
      exact (h.iden x1 hx1 y2 hy2).2 ((h'.iden x1 hx1 y2 hy2).1 e)
    · rw [hg y1 hy1, hf x2 hx2] at e
      exact ((h.iden x2 hx2 y1 hy1).2 ((h'.iden x2 hx2 y1 hy1).1 e.symm)).symm
    · rw [hg y1 hy1, hg y2 hy2] at e; rw [h'.gi _ hy1 _ hy2 e]
  refine ⟨φ, into, inj, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases h'.cov z hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨f x, h.fG x hx, hf x hx⟩
    · exact ⟨g y, h.gG y hy, hg y hy⟩
  · rw [h.src, h'.src]; exact hf _ hA.1
  · rw [h.snk, h'.snk]
    cases sr
    · exact hf _ hA.2.1
    · exact hg _ hB.2.1
  · intro u hu v hv
    constructor
    · intro he
      rcases (h.edge u v).1 he with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
      · have hxy' := hA.2.2 _ hxy
        rw [hf x hxy'.1, hf y hxy'.2]
        exact (h'.edge _ _).2 (Or.inl ⟨x, y, hxy, rfl, rfl⟩)
      · have hxy' := hB.2.2 _ hxy
        rw [hg x hxy'.1, hg y hxy'.2]
        exact (h'.edge _ _).2 (Or.inr ⟨x, y, hxy, rfl, rfl⟩)
    · intro he
      rcases (h'.edge _ _).1 he with ⟨x, y, hxy, e1, e2⟩ | ⟨x, y, hxy, e1, e2⟩
      · have hxy' := hA.2.2 _ hxy
        rw [← hf x hxy'.1] at e1
        rw [← hf y hxy'.2] at e2
        have := inj _ hu _ (h.fG x hxy'.1) e1.symm
        have := inj _ hv _ (h.fG y hxy'.2) e2.symm
        subst_vars
        exact (h.edge _ _).2 (Or.inl ⟨x, y, hxy, rfl, rfl⟩)
      · have hxy' := hB.2.2 _ hxy
        rw [← hg x hxy'.1] at e1
        rw [← hg y hxy'.2] at e2
        have := inj _ hu _ (h.gG x hxy'.1) e1.symm
        have := inj _ hv _ (h.gG y hxy'.2) e2.symm
        subst_vars
        exact (h.edge _ _).2 (Or.inr ⟨x, y, hxy, rfl, rfl⟩)

end unique

section congr

variable {sr : Bool} {A0 A' B0 B' G : TG} {f g : ℕ → ℕ}

theorem glue_congr (hA0 : A0.WF) (hB0 : B0.WF) (hA' : A'.WF) (hB' : B'.WF) (iA : Iso A0 A')
    (iB : Iso B0 B') (h : Glue sr A' B' G f g) : ∃ f0 g0, Glue sr A0 B0 G f0 g0 := by
  obtain ⟨ψ, ψin, ψinj, ψsurj, ψs, ψt, ψE⟩ := iA
  obtain ⟨χ, χin, χinj, χsurj, χs, χt, χE⟩ := iB
  have hI : ∀ x < A0.n, ∀ y < B0.n, Ib sr A0 B0 x y = Ib sr A' B' (ψ x) (χ y) := by
    intro x hx y hy
    have e1 : ∀ z < A0.n, (ψ x = ψ z ↔ x = z) := fun z hz =>
      ⟨ψinj x hx z hz, fun e => e ▸ rfl⟩
    have e2 : ∀ z < B0.n, (χ y = χ z ↔ y = z) := fun z hz =>
      ⟨χinj y hy z hz, fun e => e ▸ rfl⟩
    have a1 := e1 A0.s hA0.1
    have a2 := e1 A0.t hA0.2.1
    have b1 := e2 B0.s hB0.1
    have b2 := e2 B0.t hB0.2.1
    rw [ψs] at a1
    rw [ψt] at a2
    rw [χs] at b1
    rw [χt] at b2
    cases sr <;> simp [Ib, a1, a2, b1, b2]
  have eA : ∀ a b, (∃ x' y', (x', y') ∈ A'.E ∧ f x' = a ∧ f y' = b) ↔
      (∃ x y, (x, y) ∈ A0.E ∧ f (ψ x) = a ∧ f (ψ y) = b) := by
    intro a b
    constructor
    · rintro ⟨x', y', hxy, e1, e2⟩
      have hb := hA'.2.2 _ hxy
      obtain ⟨x, hx, rfl⟩ := ψsurj x' hb.1
      obtain ⟨y, hy, rfl⟩ := ψsurj y' hb.2
      exact ⟨x, y, (ψE x hx y hy).2 hxy, e1, e2⟩
    · rintro ⟨x, y, hxy, e1, e2⟩
      have hb := hA0.2.2 _ hxy
      exact ⟨ψ x, ψ y, (ψE x hb.1 y hb.2).1 hxy, e1, e2⟩
  have eB : ∀ a b, (∃ x' y', (x', y') ∈ B'.E ∧ g x' = a ∧ g y' = b) ↔
      (∃ x y, (x, y) ∈ B0.E ∧ g (χ x) = a ∧ g (χ y) = b) := by
    intro a b
    constructor
    · rintro ⟨x', y', hxy, e1, e2⟩
      have hb := hB'.2.2 _ hxy
      obtain ⟨x, hx, rfl⟩ := χsurj x' hb.1
      obtain ⟨y, hy, rfl⟩ := χsurj y' hb.2
      exact ⟨x, y, (χE x hx y hy).2 hxy, e1, e2⟩
    · rintro ⟨x, y, hxy, e1, e2⟩
      have hb := hB0.2.2 _ hxy
      exact ⟨χ x, χ y, (χE x hb.1 y hb.2).1 hxy, e1, e2⟩
  refine ⟨fun x => f (ψ x), fun y => g (χ y), ?_⟩
  exact
    { fG := fun x hx => h.fG _ (ψin x hx)
      gG := fun y hy => h.gG _ (χin y hy)
      fi := fun x hx x' hx' e => ψinj x hx x' hx' (h.fi _ (ψin x hx) _ (ψin x' hx') e)
      gi := fun y hy y' hy' e => χinj y hy y' hy' (h.gi _ (χin y hy) _ (χin y' hy') e)
      cov := fun z hz => by
        rcases h.cov z hz with ⟨x', hx', e⟩ | ⟨y', hy', e⟩
        · obtain ⟨x, hx, rfl⟩ := ψsurj x' hx'
          exact Or.inl ⟨x, hx, e⟩
        · obtain ⟨y, hy, rfl⟩ := χsurj y' hy'
          exact Or.inr ⟨y, hy, e⟩
      iden := fun x hx y hy => by
        rw [hI x hx y hy]; exact h.iden _ (ψin x hx) _ (χin y hy)
      edge := fun a b => by rw [h.edge, eA, eB]
      src := by rw [h.src, ψs]
      snk := by rw [ψt, χt]; exact h.snk }

end congr

/-! ## Terms and realizations -/

/-- Series-parallel terms: a single edge, or a series (`sr = true`) or parallel (`sr = false`) composition. -/
inductive Term
  | e : Term
  | c (sr : Bool) (a b : Term) : Term

/-- Number of edges (leaves) of a term. -/
def Term.leaves : Term → ℕ
  | .e => 1
  | .c _ a b => a.leaves + b.leaves

theorem Term.leaves_pos : ∀ t : Term, 1 ≤ t.leaves
  | .e => le_rfl
  | .c _ a b => by simp only [Term.leaves]; have := a.leaves_pos; omega

/-- `Realizes t G`: `G` is (a labelling of) the two-terminal graph of the term `t`. -/
inductive Realizes : Term → TG → Prop
  | edge (G : TG) : G.n = 2 → G.s < 2 → G.t < 2 → G.s ≠ G.t → G.E = [(G.s, G.t)] →
      Realizes .e G
  | comp {sr : Bool} {a b : Term} {A B G : TG} {f g : ℕ → ℕ} :
      Realizes a A → Realizes b B → Glue sr A B G f g → Realizes (.c sr a b) G

theorem Realizes.wf {t : Term} {G : TG} (h : Realizes t G) : G.WF := by
  induction h with
  | edge G h1 h2 h3 h4 h5 =>
    refine ⟨by omega, by omega, ?_⟩
    intro e he
    rw [h5] at he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by omega, by omega⟩
  | @comp sr a b A B G f g _ _ hg ihA ihB =>
    refine ⟨?_, ?_, ?_⟩
    · rw [hg.src]; exact hg.fG _ ihA.1
    · rw [hg.snk]
      cases sr
      · exact hg.fG _ ihA.2.1
      · exact hg.gG _ ihB.2.1
    · intro e he
      have := (hg.edge e.1 e.2).1 he
      rcases this with ⟨x, y, hxy, e1, e2⟩ | ⟨x, y, hxy, e1, e2⟩
      · have hb := ihA.2.2 _ hxy
        exact ⟨e1 ▸ hg.fG _ hb.1, e2 ▸ hg.fG _ hb.2⟩
      · have hb := ihB.2.2 _ hxy
        exact ⟨e1 ▸ hg.gG _ hb.1, e2 ▸ hg.gG _ hb.2⟩

/-! ## Checking a glueing -/

/-- Decidable form of `Glue` for explicit images `fl`, `gl` of the vertices of `A` and `B`. -/
def GlueChk (sr : Bool) (A B G : TG) (fl gl : List ℕ) : Prop :=
  fl.length = A.n ∧ gl.length = B.n ∧ (∀ z ∈ fl, z < G.n) ∧ (∀ z ∈ gl, z < G.n) ∧ fl.Nodup ∧
    gl.Nodup ∧ (∀ z ∈ List.range G.n, z ∈ fl ∨ z ∈ gl) ∧
    (∀ x ∈ List.range A.n, ∀ y ∈ List.range B.n,
      (fl.getD x 0 = gl.getD y 0 ↔ Ib sr A B x y = true)) ∧
    (∀ e ∈ A.E, (fl.getD e.1 0, fl.getD e.2 0) ∈ G.E) ∧
    (∀ e ∈ B.E, (gl.getD e.1 0, gl.getD e.2 0) ∈ G.E) ∧
    (∀ e ∈ G.E, (∃ d ∈ A.E, (fl.getD d.1 0, fl.getD d.2 0) = e) ∨
      ∃ d ∈ B.E, (gl.getD d.1 0, gl.getD d.2 0) = e) ∧
    G.s = fl.getD A.s 0 ∧ G.t = (if sr then gl.getD B.t 0 else fl.getD A.t 0)

instance (sr : Bool) (A B G : TG) (fl gl : List ℕ) : Decidable (GlueChk sr A B G fl gl) := by
  unfold GlueChk; infer_instance

theorem getD_mem {l : List ℕ} {x : ℕ} (h : x < l.length) : l.getD x 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem getD_inj {l : List ℕ} (hl : l.Nodup) {x y : ℕ} (hx : x < l.length) (hy : y < l.length)
    (e : l.getD x 0 = l.getD y 0) : x = y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hy] at e
  exact (List.Nodup.getElem_inj_iff hl).1 (by simpa using e)

theorem GlueChk.toGlue {sr : Bool} {A B G : TG} {fl gl : List ℕ} (h : GlueChk sr A B G fl gl) :
    Glue sr A B G (fun x => fl.getD x 0) (fun y => gl.getD y 0) := by
  obtain ⟨hl1, hl2, hr1, hr2, hn1, hn2, hc, hi, he1, he2, he3, hs, ht⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hs, ht⟩
  · intro x hx; exact hr1 _ (getD_mem (by omega))
  · intro y hy; exact hr2 _ (getD_mem (by omega))
  · intro x hx x' hx' e; exact getD_inj hn1 (by omega) (by omega) e
  · intro y hy y' hy' e; exact getD_inj hn2 (by omega) (by omega) e
  · intro z hz
    rcases hc z (List.mem_range.2 hz) with h1 | h1
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h1
      refine Or.inl ⟨i, by omega, ?_⟩
      show fl.getD i 0 = z
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simpa using e
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h1
      refine Or.inr ⟨i, by omega, ?_⟩
      show gl.getD i 0 = z
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simpa using e
  · intro x hx y hy; exact hi x (List.mem_range.2 hx) y (List.mem_range.2 hy)
  · intro a b
    constructor
    · intro hab
      rcases he3 (a, b) hab with ⟨d, hd, e⟩ | ⟨d, hd, e⟩
      · exact Or.inl ⟨d.1, d.2, hd, congrArg Prod.fst e, congrArg Prod.snd e⟩
      · exact Or.inr ⟨d.1, d.2, hd, congrArg Prod.fst e, congrArg Prod.snd e⟩
    · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
      · exact he1 (x, y) hxy
      · exact he2 (x, y) hxy

/-! ## The census graphs and the closure check -/

/-- The labelled graph of a census record: source `0`, sink `n - 1`. -/
def tgOf (r : Rec) : TG := ⟨r.n, 0, r.n - 1, r.edges⟩

/-- Number of edges of a census record. -/
def ecount (r : Rec) : ℕ := r.edges.length

theorem rec_ok {r : Rec} (hr : r ∈ census) : recOK r = true := List.all_eq_true.1 census_ok r hr

theorem tgOf_wf {r : Rec} (hr : r ∈ census) : (tgOf r).WF := by
  have h := rec_ok hr
  simp only [recOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn, -⟩, he⟩, -⟩, -⟩ := h
  refine ⟨hn, by show r.n - 1 < r.n; omega, ?_⟩
  intro e hex
  have := (edgesOK_iff he e.1 e.2).1 hex
  exact ⟨(mem_dec.1 this.1).1, this.2⟩

/-- The bucket of census graphs with `e` edges. -/
noncomputable def bktOf : ℕ → List Rec
  | 1 => bkt1
  | 2 => bkt2
  | 3 => bkt3
  | 4 => bkt4
  | 5 => bkt5
  | 6 => bkt6
  | 7 => bkt7
  | 8 => bkt8
  | 9 => bkt9
  | _ => []

theorem mem_census {r : Rec} (hr : r ∈ census) : ∃ a < 9, r ∈ bktOf (a + 1) := by
  unfold census at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact ⟨0, by norm_num, h⟩
  · exact ⟨1, by norm_num, h⟩
  · exact ⟨2, by norm_num, h⟩
  · exact ⟨3, by norm_num, h⟩
  · exact ⟨4, by norm_num, h⟩
  · exact ⟨5, by norm_num, h⟩
  · exact ⟨6, by norm_num, h⟩
  · exact ⟨7, by norm_num, h⟩
  · exact ⟨8, by norm_num, h⟩

theorem bktOf_sub (e : ℕ) {r : Rec} (hr : r ∈ bktOf e) : r ∈ census := by
  unfold census
  simp only [List.mem_append]
  unfold bktOf at hr
  split at hr <;> simp_all

theorem bkt_ecount : ∀ a < 9, ∀ r ∈ bktOf (a + 1), ecount r = a + 1 := by decide +kernel

/-- The single-edge graph is in the census. -/
theorem base_rep : ∃ r ∈ census, r.n = 2 ∧ r.edges = [(0, 1)] := by decide +kernel

/-- The witness `w` shows that the glueing of `A` and `B` is a census graph with at most as many edges. -/
noncomputable def witOK (sr : Bool) (A B : Rec) (w : Wit) : Bool :=
  match (bktOf w.eC)[w.idx]? with
  | none => false
  | some C => decide (ecount C ≤ ecount A + ecount B) &&
      decide (GlueChk sr (tgOf A) (tgOf B) (tgOf C) w.f w.g)

/-- One row: for every `B` a series and a parallel witness. -/
noncomputable def rowOK (A : Rec) : List Rec → List Wit → Bool
  | [], ws => ws.isEmpty
  | B :: Bs, w1 :: w2 :: ws => witOK true A B w1 && witOK false A B w2 && rowOK A Bs ws
  | _ :: _, _ => false

/-- All rows of one bucket. -/
noncomputable def rowsOK (Bs : List Rec) : List Rec → List (List Wit) → Bool
  | [], rows => rows.isEmpty
  | A :: As, row :: rows => rowOK A Bs row && rowsOK Bs As rows
  | _ :: _, [] => false

/-- The partner graphs of a row of `a` edges: all graphs with at most `9 - a` edges. -/
noncomputable def bsFor (a : ℕ) : List Rec := (List.range (9 - a)).flatMap (fun k => bktOf (k + 1))

theorem rowOK_sound {A : Rec} : ∀ (Bs : List Rec) (ws : List Wit), rowOK A Bs ws = true →
    ∀ B ∈ Bs, ∃ w1 w2, witOK true A B w1 = true ∧ witOK false A B w2 = true := by
  intro Bs
  induction Bs with
  | nil => intro ws _ B hB; simp at hB
  | cons B' Bs ih =>
    intro ws h B hB
    match ws, h with
    | w1 :: w2 :: ws, h =>
      simp only [rowOK, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hB with rfl | hB
      · exact ⟨w1, w2, h.1.1, h.1.2⟩
      · exact ih ws h.2 B hB

theorem rowsOK_sound (Bs : List Rec) : ∀ (As : List Rec) (rows : List (List Wit)),
    rowsOK Bs As rows = true → ∀ A ∈ As, ∀ B ∈ Bs,
      ∃ w1 w2, witOK true A B w1 = true ∧ witOK false A B w2 = true := by
  intro As
  induction As with
  | nil => intro rows _ A hA; simp at hA
  | cons A' As ih =>
    intro rows h A hA
    match rows, h with
    | row :: rows, h =>
      simp only [rowsOK, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hA with rfl | hA
      · exact rowOK_sound Bs row h.1
      · exact ih rows h.2 A hA

theorem witOK_sound {sr : Bool} {A B : Rec} {w : Wit} (h : witOK sr A B w = true) :
    ∃ C ∈ census, ecount C ≤ ecount A + ecount B ∧
      GlueChk sr (tgOf A) (tgOf B) (tgOf C) w.f w.g := by
  unfold witOK at h
  cases hC : (bktOf w.eC)[w.idx]? with
  | none => rw [hC] at h; simp at h
  | some C =>
    rw [hC] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨C, bktOf_sub w.eC (List.mem_of_getElem? hC), h.1, h.2⟩


/-! ## Tiled closure table -/

/-- A segment of a list. -/
def tile {α : Type} (l : List α) (s n : ℕ) : List α := (l.drop s).take n

/-- The tiles `(start, length)` are consecutive, nonempty and end exactly at `len`. -/
def tilesOK : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | pos, len, [] => pos == len
  | pos, len, (s, l) :: ts => (s == pos) && decide (0 < l) && tilesOK (pos + l) len ts

theorem tilesOK_cover : ∀ (ts : List (ℕ × ℕ)) (pos len : ℕ), tilesOK pos len ts = true →
    ∀ i, pos ≤ i → i < len → ∃ t ∈ ts, t.1 ≤ i ∧ i < t.1 + t.2 := by
  intro ts
  induction ts with
  | nil => intro pos len h i h1 h2; simp [tilesOK] at h; omega
  | cons t ts ih =>
    intro pos len h i h1 h2
    obtain ⟨s, l⟩ := t
    simp only [tilesOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hs, hl⟩, hr⟩ := h
    by_cases hi : i < pos + l
    · exact ⟨(s, l), List.mem_cons_self, by simp; omega, by simp; omega⟩
    · obtain ⟨t', ht', h3⟩ := ih (pos + l) len hr i (by omega) h2
      exact ⟨t', List.mem_cons_of_mem _ ht', h3⟩

theorem mem_tile {α : Type} {l : List α} {s n i : ℕ} (hi : i < l.length) (h1 : s ≤ i) (h2 : i < s + n) :
    l[i] ∈ tile l s n := by
  unfold tile
  rw [List.mem_iff_getElem]
  refine ⟨i - s, by simp; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]
  congr 1; omega

theorem cover_tiles {As Bs : List Rec} {tiles : List (ℕ × ℕ × List (List Wit))}
    (h1 : tilesOK 0 Bs.length (tiles.map (fun t => (t.1, t.2.1))) = true)
    (h2 : ∀ t ∈ tiles, rowsOK (tile Bs t.1 t.2.1) As t.2.2 = true) :
    ∀ A ∈ As, ∀ B ∈ Bs, ∃ w1 w2, witOK true A B w1 = true ∧ witOK false A B w2 = true := by
  intro A hA B hB
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hB
  obtain ⟨t', ht', h3, h4⟩ := tilesOK_cover _ 0 _ h1 i (by omega) hi
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  exact rowsOK_sound _ _ _ (h2 t ht) A hA _ (mem_tile hi h3 h4)

/-! ## Derivations -/

/-- The derivation `d` shows that the census graph `C` is a single edge or a glueing of two census graphs
with `ecount A + ecount B = ecount C`. -/
noncomputable def derOK (C : Rec) (d : Der) : Bool :=
  if d.ea = 0 then decide (C.n = 2) && decide (C.edges = [(0, 1)])
  else
    match (bktOf d.ea)[d.ia]?, (bktOf d.eb)[d.ib]? with
    | some A, some B => decide (ecount A + ecount B = ecount C) &&
        decide (GlueChk d.sr (tgOf A) (tgOf B) (tgOf C) d.f d.g)
    | _, _ => false

/-- One derivation per record, in order. -/
noncomputable def dersOK : List Rec → List Der → Bool
  | [], ds => ds.isEmpty
  | C :: Cs, d :: ds => derOK C d && dersOK Cs ds
  | _ :: _, [] => false

theorem dersOK_sound : ∀ (Cs : List Rec) (ds : List Der), dersOK Cs ds = true →
    ∀ C ∈ Cs, ∃ d, derOK C d = true := by
  intro Cs
  induction Cs with
  | nil => intro ds _ C hC; simp at hC
  | cons C' Cs ih =>
    intro ds h C hC
    match ds, h with
    | d :: ds, h =>
      simp only [dersOK, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hC with rfl | hC
      · exact ⟨d, h.1⟩
      · exact ih ds h.2 C hC

theorem derOK_sound {C : Rec} {d : Der} (h : derOK C d = true) :
    (C.n = 2 ∧ C.edges = [(0, 1)]) ∨
      ∃ A ∈ census, ∃ B ∈ census, ecount A + ecount B = ecount C ∧
        GlueChk d.sr (tgOf A) (tgOf B) (tgOf C) d.f d.g := by
  unfold derOK at h
  by_cases h0 : d.ea = 0
  · rw [if_pos h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl h
  · rw [if_neg h0] at h
    right
    cases hA : (bktOf d.ea)[d.ia]? with
    | none => rw [hA] at h; simp at h
    | some A =>
      cases hB : (bktOf d.eb)[d.ib]? with
      | none => rw [hA, hB] at h; simp at h
      | some B =>
        rw [hA, hB] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨A, bktOf_sub _ (List.mem_of_getElem? hA), B,
          bktOf_sub _ (List.mem_of_getElem? hB), h.1, h.2⟩

theorem ecount_pos {A : Rec} (hA : A ∈ census) : 1 ≤ ecount A := by
  obtain ⟨a, ha, hAa⟩ := mem_census hA
  have := bkt_ecount a ha A hAa
  omega

end Formal.Stats.TransformerPebbling.Complete
