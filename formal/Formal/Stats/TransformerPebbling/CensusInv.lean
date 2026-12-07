import Formal.Stats.TransformerPebbling.CensusRealize

/-!
# Result 5, an isomorphism invariant of two-terminal graphs

`key G` is an isomorphism invariant of a two-terminal graph (`key_inv`): three rounds of colour refinement in
which a vertex's colour is paired with the sums of the colours of its in- and of its out-neighbours, then the
vertex count, the edge count, the sum of the final colours and the final colours of the two terminals,
combined with `Nat.pair`. (`CensusKeys`: the kernel checks that the keys of the graphs in each edge-count
bucket are pairwise distinct; `CensusDistinct`: two different listed graphs are never isomorphic, so the counts
1397 and 278 are counts of isomorphism classes.)
-/

set_option Elab.async false

namespace Formal.Stats.TransformerPebbling.Complete

open Census CensusData

/-- Sum over the edges into `v` of the colours of their tails. -/
def sIn (G : TG) (l : List ℕ) (v : ℕ) : ℕ :=
  ((G.E.filter (fun e => e.2 == v)).map (fun e => l.getD e.1 0)).sum

/-- Sum over the edges out of `v` of the colours of their heads. -/
def sOut (G : TG) (l : List ℕ) (v : ℕ) : ℕ :=
  ((G.E.filter (fun e => e.1 == v)).map (fun e => l.getD e.2 0)).sum

/-- One round of colour refinement. -/
def layer (G : TG) (l : List ℕ) : List ℕ :=
  (List.range G.n).map (fun v => Nat.pair (Nat.pair (l.getD v 0) (sIn G l v)) (sOut G l v))

/-- Sum of the entries below `n`. -/
def tot (G : TG) (l : List ℕ) : ℕ := ((List.range G.n).map (fun v => l.getD v 0)).sum

/-- The in-sums of a colouring as a list. -/
def psums (G : TG) (l : List ℕ) : List ℕ := (List.range G.n).map (sIn G l)

/-- The constant colouring. -/
def ones (G : TG) : List ℕ := List.replicate G.n 1

/-- The colours after three rounds. -/
def cols3 (G : TG) : List ℕ := layer G (layer G (layer G (ones G)))

/-- The edge count, as the sum of the in-sums of the constant colouring. -/
def eCnt (G : TG) : ℕ := tot G (psums G (ones G))

/-- The isomorphism invariant. -/
def key (G : TG) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair (Nat.pair (tot G (ones G)) (eCnt G)) (tot G (cols3 G)))
    ((cols3 G).getD G.s 0)) ((cols3 G).getD G.t 0)

/-! ### Invariance under isomorphism -/

theorem getD_map_range {n : ℕ} {f : ℕ → ℕ} {x : ℕ} (hx : x < n) :
    ((List.range n).map f).getD x 0 = f x := by
  rw [List.getD_eq_getElem?_getD]; simp [hx]

theorem getD_ones {G : TG} {x : ℕ} (hx : x < G.n) : (ones G).getD x 0 = 1 := by
  unfold ones; rw [List.getD_eq_getElem?_getD]; simp [hx]

theorem list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ v ∈ Finset.range n, f v := by
  rw [Finset.sum_eq_multiset_sum]; rfl

theorem sumE {E : List (ℕ × ℕ)} (hE : E.Nodup) (p : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℕ) :
    ((E.filter p).map f).sum = ∑ e ∈ E.toFinset.filter (fun e => p e = true), f e := by
  rw [← List.sum_toFinset f (hE.filter p), List.toFinset_filter]

section inv

variable {C G : TG} {φ : ℕ → ℕ}

structure IsoData (C G : TG) (φ : ℕ → ℕ) : Prop where
  wfC : C.WF
  wfG : G.WF
  ndC : C.E.Nodup
  ndG : G.E.Nodup
  into : ∀ x < C.n, φ x < G.n
  inj : ∀ x < C.n, ∀ y < C.n, φ x = φ y → x = y
  surj : ∀ z < G.n, ∃ x < C.n, φ x = z
  edge : ∀ u < C.n, ∀ v < C.n, ((u, v) ∈ C.E ↔ (φ u, φ v) ∈ G.E)

theorem tot_inv (h : IsoData C G φ) {l1 l2 : List ℕ} (hl : ∀ x < C.n, l1.getD x 0 = l2.getD (φ x) 0) :
    tot C l1 = tot G l2 := by
  unfold tot
  rw [list_sum_range, list_sum_range]
  refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
  · intro x hx; exact Finset.mem_range.2 (h.into x (Finset.mem_range.1 hx))
  · intro x hx y hy e; exact h.inj x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) e
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := h.surj z (Finset.mem_range.1 hz)
    exact ⟨x, Finset.mem_range.2 hx, rfl⟩
  · intro x hx; exact hl x (Finset.mem_range.1 hx)

theorem sIn_inv (h : IsoData C G φ) {l1 l2 : List ℕ} (hl : ∀ x < C.n, l1.getD x 0 = l2.getD (φ x) 0)
    {x : ℕ} (hx : x < C.n) : sIn C l1 x = sIn G l2 (φ x) := by
  unfold sIn
  rw [sumE h.ndC, sumE h.ndG]
  refine Finset.sum_bij (fun e _ => (φ e.1, φ e.2)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he ⊢
    have hb := h.wfC.2.2 e he.1
    refine ⟨(h.edge _ hb.1 _ hb.2).1 he.1, ?_⟩
    rw [he.2]
  · intro e he e' he' ee
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he he'
    have hb := h.wfC.2.2 e he.1
    have hb' := h.wfC.2.2 e' he'.1
    simp only [Prod.mk.injEq] at ee
    exact Prod.ext (h.inj _ hb.1 _ hb'.1 ee.1) (h.inj _ hb.2 _ hb'.2 ee.2)
  · intro e' he'
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he'
    have hb := h.wfG.2.2 e' he'.1
    obtain ⟨u, hu, hu'⟩ := h.surj _ hb.1
    obtain ⟨w, hw, hw'⟩ := h.surj _ hb.2
    have hw2 : w = x := h.inj _ hw _ hx (by rw [hw', he'.2])
    subst hw2
    refine ⟨(u, w), ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq]
      refine ⟨(h.edge _ hu _ hw).2 ?_, trivial⟩
      rw [hu', hw']; exact he'.1
    · simp [hu', hw']
  · intro e he
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he
    exact hl e.1 (h.wfC.2.2 e he.1).1

theorem sOut_inv (h : IsoData C G φ) {l1 l2 : List ℕ} (hl : ∀ x < C.n, l1.getD x 0 = l2.getD (φ x) 0)
    {x : ℕ} (hx : x < C.n) : sOut C l1 x = sOut G l2 (φ x) := by
  unfold sOut
  rw [sumE h.ndC, sumE h.ndG]
  refine Finset.sum_bij (fun e _ => (φ e.1, φ e.2)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he ⊢
    have hb := h.wfC.2.2 e he.1
    refine ⟨(h.edge _ hb.1 _ hb.2).1 he.1, ?_⟩
    rw [he.2]
  · intro e he e' he' ee
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he he'
    have hb := h.wfC.2.2 e he.1
    have hb' := h.wfC.2.2 e' he'.1
    simp only [Prod.mk.injEq] at ee
    exact Prod.ext (h.inj _ hb.1 _ hb'.1 ee.1) (h.inj _ hb.2 _ hb'.2 ee.2)
  · intro e' he'
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he'
    have hb := h.wfG.2.2 e' he'.1
    obtain ⟨u, hu, hu'⟩ := h.surj _ hb.1
    obtain ⟨w, hw, hw'⟩ := h.surj _ hb.2
    have hu2 : u = x := h.inj _ hu _ hx (by rw [hu', he'.2])
    subst hu2
    refine ⟨(u, w), ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq]
      refine ⟨(h.edge _ hu _ hw).2 ?_, trivial⟩
      rw [hu', hw']; exact he'.1
    · simp [hu', hw']
  · intro e he
    simp only [Finset.mem_filter, List.mem_toFinset, beq_iff_eq] at he
    exact hl e.2 (h.wfC.2.2 e he.1).2

theorem layer_inv (h : IsoData C G φ) {l1 l2 : List ℕ}
    (hl : ∀ x < C.n, l1.getD x 0 = l2.getD (φ x) 0) :
    ∀ x < C.n, (layer C l1).getD x 0 = (layer G l2).getD (φ x) 0 := by
  intro x hx
  unfold layer
  rw [getD_map_range hx, getD_map_range (h.into x hx), hl x hx, sIn_inv h hl hx, sOut_inv h hl hx]

theorem psums_inv (h : IsoData C G φ) {l1 l2 : List ℕ}
    (hl : ∀ x < C.n, l1.getD x 0 = l2.getD (φ x) 0) :
    ∀ x < C.n, (psums C l1).getD x 0 = (psums G l2).getD (φ x) 0 := by
  intro x hx
  unfold psums
  rw [getD_map_range hx, getD_map_range (h.into x hx), sIn_inv h hl hx]

theorem ones_inv (h : IsoData C G φ) : ∀ x < C.n, (ones C).getD x 0 = (ones G).getD (φ x) 0 := by
  intro x hx; rw [getD_ones hx, getD_ones (h.into x hx)]

theorem cols3_inv (h : IsoData C G φ) : ∀ x < C.n, (cols3 C).getD x 0 = (cols3 G).getD (φ x) 0 :=
  layer_inv h (layer_inv h (layer_inv h (ones_inv h)))

/-- The invariant is preserved by terminal-preserving isomorphisms. -/
theorem key_inv (h : IsoData C G φ) (hs : φ C.s = G.s) (ht : φ C.t = G.t) : key C = key G := by
  have e1 := cols3_inv h C.s h.wfC.1
  have e2 := cols3_inv h C.t h.wfC.2.1
  rw [hs] at e1
  rw [ht] at e2
  unfold key eCnt
  rw [tot_inv h (ones_inv h), tot_inv h (psums_inv h (ones_inv h)), tot_inv h (cols3_inv h), e1, e2]

end inv

end Formal.Stats.TransformerPebbling.Complete
