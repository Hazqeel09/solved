import Formal.Stats.TransformerPebbling.Transformer

/-!
# Upper bounds of Result 4: explicit schedules for all `L, H`
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

namespace Dag

section api

variable {V : Type*} [DecidableEq V] {G : Dag V} {sl : Bool} {keep : Finset V} {K : ℕ}

theorem Reach.place_c {C D : Finset V} (h : Reach G sl keep (fun X : Finset V => X.card ≤ K) C D)
    {v : V} (hv : v ∈ G.verts) (hn : v ∉ D) (hp : G.pred v ⊆ D) (hc : D.card + 1 ≤ K) :
    Reach G sl keep (fun X : Finset V => X.card ≤ K) C (insert v D) :=
  h.place hv hn hp (le_trans (card_ins v D) hc)

theorem Reach.slide_c {C D : Finset V} (h : Reach G sl keep (fun X : Finset V => X.card ≤ K) C D)
    (hsl : sl = true) {u v : V} (hv : v ∈ G.verts) (hn : v ∉ D) (hu : u ∈ G.pred v)
    (hp : G.pred v ⊆ D) (hk : u ∉ keep) :
    Reach G sl keep (fun X : Finset V => X.card ≤ K) C (insert v (D.erase u)) :=
  h.slide hsl hv hn hu hp hk (le_trans (card_slide_le v (hp hu)) h.start_P.2)

theorem Reach.remove_c {C D : Finset V} (h : Reach G sl keep (fun X : Finset V => X.card ≤ K) C D)
    {u : V} (hu : u ∈ D) (hk : u ∉ keep) :
    Reach G sl keep (fun X : Finset V => X.card ≤ K) C (D.erase u) :=
  h.remove hu hk (le_trans (Finset.card_erase_le) h.start_P.2)

end api

end Dag

section transformer

variable {L H K : ℕ}


/-- One head, keeping the block input pebbled (`x` is needed afterwards). -/
theorem head_keep {b j : ℕ} (hb : b < L) (hj : j < H) {B : Finset TV} (hx : inp b ∈ B)
    (h1 : ln b ∉ B) (h2 : qq b j ∉ B) (h3 : kk b j ∉ B) (h4 : vv b j ∉ B) (h5 : aa b j ∉ B)
    (hK : B.card + 3 ≤ K) :
    Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) B (insert (aa b j) B) := by
  have c1 := card_ins (ln b) B
  have c2 := card_ins (qq b j) (insert (ln b) B)
  have c3 := card_ins (kk b j) (insert (qq b j) (insert (ln b) B))
  have r0 : Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) B B :=
    Reach.refl _ (by omega)
  have r1 := r0.place_c (v := ln b) (by simp [tv_verts, InV, hb]) h1
    (by simp [tv_pred, tpred, hx]) (by omega)
  have r2 := r1.place_c (v := qq b j) (by simp [tv_verts, InV, hb, hj]) (by simp [h2])
    (by simp [tv_pred, tpred]) (by omega)
  have r3 := r2.place_c (v := kk b j) (by simp [tv_verts, InV, hb, hj]) (by simp [h3])
    (by simp [tv_pred, tpred]) (by omega)
  have r4 := r3.slide_c rfl (u := ln b) (v := vv b j) (by simp [tv_verts, InV, hb, hj])
    (by simp [h4]) (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp)
  have r5 := r4.slide_c rfl (u := qq b j) (v := aa b j) (by simp [tv_verts, InV, hb, hj])
    (by simp [h5]) (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp) (by simp)
  have r6 := r5.remove_c (u := kk b j) (by simp) (by simp)
  have r7 := r6.remove_c (u := vv b j) (by simp) (by simp)
  refine r7.cast ?_
  ext x
  by_cases hx5 : x = ln b ∨ x = qq b j ∨ x = kk b j ∨ x = vv b j ∨ x = aa b j
  · rcases hx5 with rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4, h5]
  · push Not at hx5
    simp [hx5]


/-- One head when the block input is `x_0` (a source): `x_0` is re-placed and slid onto `h`. -/
theorem head_fresh {j : ℕ} (hL : 1 ≤ L) (hj : j < H) {B : Finset TV} (h0 : inp 0 ∉ B)
    (h1 : ln 0 ∉ B) (h2 : qq 0 j ∉ B) (h3 : kk 0 j ∉ B) (h4 : vv 0 j ∉ B) (h5 : aa 0 j ∉ B)
    (hK : B.card + 3 ≤ K) :
    Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) B (insert (aa 0 j) B) := by
  have hL' : 0 < L := hL
  have c1 := card_ins (inp 0) B
  have c2 := card_slide_le (u := inp 0) (D := insert (inp 0) B) (ln 0) (by simp)
  have c3 := card_ins (qq 0 j) (insert (ln 0) ((insert (inp 0) B).erase (inp 0)))
  have c4 := card_ins (kk 0 j) (insert (qq 0 j) (insert (ln 0) ((insert (inp 0) B).erase (inp 0))))
  have r0 : Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) B B :=
    Reach.refl _ (by omega)
  have r1 := r0.place_c (v := inp 0) (by simp [tv_verts, InV]) h0
    (by simp [tv_pred, tpred]) (by omega)
  have r2 := r1.slide_c rfl (u := inp 0) (v := ln 0) (by simp [tv_verts, InV, hL'])
    (by simp [h1]) (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp)
  have r3 := r2.place_c (v := qq 0 j) (by simp [tv_verts, InV, hL', hj]) (by simp [h2])
    (by simp [tv_pred, tpred]) (by omega)
  have r4 := r3.place_c (v := kk 0 j) (by simp [tv_verts, InV, hL', hj]) (by simp [h3])
    (by simp [tv_pred, tpred]) (by omega)
  have r5 := r4.slide_c rfl (u := ln 0) (v := vv 0 j) (by simp [tv_verts, InV, hL', hj])
    (by simp [h4]) (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp)
  have r6 := r5.slide_c rfl (u := qq 0 j) (v := aa 0 j) (by simp [tv_verts, InV, hL', hj])
    (by simp [h5]) (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp) (by simp)
  have r7 := r6.remove_c (u := kk 0 j) (by simp) (by simp)
  have r8 := r7.remove_c (u := vv 0 j) (by simp) (by simp)
  refine r8.cast ?_
  ext x
  by_cases hx5 : x = inp 0 ∨ x = ln 0 ∨ x = qq 0 j ∨ x = kk 0 j ∨ x = vv 0 j ∨ x = aa 0 j
  · rcases hx5 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4, h5]
  · push Not at hx5
    simp [hx5]

theorem heads_keep {b : ℕ} (hb : b < L) (hK : H + 3 ≤ K) :
    ∀ j ≤ H, Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) {inp b}
      (insert (inp b) ((Finset.range j).image (aa b))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine (Reach.refl {inp b} (by simp; omega)).cast ?_
    simp
  | succ j ih =>
    intro hj
    have hj' : j < H := by omega
    have hcard : (insert (inp b) ((Finset.range j).image (aa b))).card ≤ j + 1 := by
      have := card_ins (inp b) ((Finset.range j).image (aa b))
      have := Finset.card_image_le (s := Finset.range j) (f := aa b)
      simp only [Finset.card_range] at this
      omega
    have step := head_keep (L := L) (H := H) (K := K) hb hj'
      (B := insert (inp b) ((Finset.range j).image (aa b))) (by simp)
      (by simp [Finset.mem_image]) (by simp [Finset.mem_image]) (by simp [Finset.mem_image])
      (by simp [Finset.mem_image]) (by simp [Finset.mem_image]) (by omega)
    refine (ih (by omega)).trans (step.cast ?_)
    rw [Finset.range_add_one, Finset.image_insert, Finset.insert_comm]

theorem heads_fresh (hL : 1 ≤ L) (hK : H + 2 ≤ K) :
    ∀ j ≤ H, Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) ∅
      ((Finset.range j).image (aa 0)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine (Reach.refl ∅ (by simp)).cast ?_
    simp
  | succ j ih =>
    intro hj
    have hj' : j < H := by omega
    have hcard : ((Finset.range j).image (aa 0)).card ≤ j := by
      have := Finset.card_image_le (s := Finset.range j) (f := aa 0)
      simp only [Finset.card_range] at this
      exact this
    have step := head_fresh (L := L) (H := H) (K := K) hL hj'
      (B := (Finset.range j).image (aa 0)) (by simp [Finset.mem_image])
      (by simp [Finset.mem_image]) (by simp [Finset.mem_image]) (by simp [Finset.mem_image])
      (by simp [Finset.mem_image]) (by simp [Finset.mem_image]) (by omega)
    refine (ih (by omega)).trans (step.cast ?_)
    rw [Finset.range_add_one, Finset.image_insert]

/-- From `{x} ∪ {a_j}` to `{y}`: `o` by sliding one `a`, `y` by sliding `o`, drop `x`. -/
theorem mid_keep {b : ℕ} (hb : b < L) (hH : 1 ≤ H) (hK : H + 1 ≤ K) :
    Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K)
      (insert (inp b) ((Finset.range H).image (aa b))) {yy b} := by
  set A : Finset TV := (Finset.range H).image (aa b) with hA
  have hAc : A.card ≤ H := by
    have := Finset.card_image_le (s := Finset.range H) (f := aa b)
    simp only [Finset.card_range] at this
    exact this
  have hcF := card_ins (inp b) A
  have a0 : aa b 0 ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hH, rfl⟩
  have r0 : Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K)
      (insert (inp b) A) (insert (inp b) A) := Reach.refl _ (by omega)
  have r1 := r0.slide_c rfl (u := aa b 0) (v := oo b) (by simp [tv_verts, InV, hb])
    (by simp [hA, Finset.mem_image]) (by simp [tv_pred, tpred]; exact hH) (by
      intro x hx
      simp only [tv_pred, tpred, hA] at hx
      exact Finset.mem_insert_of_mem hx) (by simp)
  have r2 := r1.remove_sub (fun X Y hYX hX => le_trans (Finset.card_le_card hYX) hX)
    (A.erase (aa b 0)) (by
      intro x hx
      have := Finset.mem_erase.mp hx
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨this.1, Finset.mem_insert_of_mem this.2⟩))
    (by simp)
  have r3 := r2.slide_c rfl (u := oo b) (v := yy b) (by simp [tv_verts, InV, hb])
    (by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
        Finset.mem_range, hA]
      simp)
    (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [hA, Finset.mem_image]
      · simp [hA, Finset.mem_image]) (by simp)
  have r4 := r3.remove_c (u := inp b) (by simp [hA, Finset.mem_image]) (by simp)
  refine r4.cast ?_
  ext x
  by_cases hx3 : x = yy b ∨ x = inp b ∨ x = oo b
  · rcases hx3 with rfl | rfl | rfl <;> simp [hA, Finset.mem_image]
  · push Not at hx3
    simp [hA, Finset.mem_image, hx3]

/-- The second half of a block: from `{y}` to `{x_next}` (peak 2). -/
theorem tail2 {b : ℕ} (hb : b < L) (hK : 2 ≤ K) :
    Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) {yy b} {inp (b + 1)} := by
  have r0 : Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) {yy b} {yy b} :=
    Reach.refl _ (by simp; omega)
  have r1 := r0.place_c (v := hh b) (by simp [tv_verts, InV, hb]) (by simp)
    (by simp [tv_pred, tpred]) (by simp; omega)
  have r2 := r1.slide_c rfl (u := hh b) (v := uu b) (by simp [tv_verts, InV, hb]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp)
  have r3 := r2.slide_c rfl (u := uu b) (v := gg b) (by simp [tv_verts, InV, hb]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp)
  have r4 := r3.slide_c rfl (u := gg b) (v := dd b) (by simp [tv_verts, InV, hb]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp)
  have r5 := r4.slide_c rfl (u := dd b) (v := inp (b + 1)) (by simp [tv_verts, InV, hb]) (by simp)
    (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp) (by simp)
  have r6 := r5.remove_c (u := yy b) (by simp) (by simp)
  refine r6.cast ?_
  ext x
  by_cases hx : x = inp (b + 1) ∨ x = yy b
  · rcases hx with rfl | rfl <;> simp
  · push Not at hx
    simp [hx]


/-- A full block keeping `x_b` pebbled while the heads are computed (peak `H + 3`). -/
theorem block_keep {b : ℕ} (hb : b < L) (hH : 1 ≤ H) (hK : H + 3 ≤ K) :
    Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) {inp b} {inp (b + 1)} :=
  ((heads_keep hb hK H le_rfl).trans (mid_keep hb hH (by omega))).trans (tail2 hb (by omega))

theorem chain_keep (hH : 1 ≤ H) (hK : H + 3 ≤ K) :
    ∀ n ≤ L, Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) {inp 0}
      {inp n} := by
  intro n
  induction n with
  | zero => intro _; exact Reach.refl _ (by simp; omega)
  | succ n ih => intro hn; exact (ih (by omega)).trans (block_keep (by omega) hH hK)

theorem start_keep (hK : 1 ≤ K) :
    Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) ∅ {inp 0} := by
  have r0 : Reach (transformerDag L H) true ∅ (fun X : Finset TV => X.card ≤ K) ∅ ∅ :=
    Reach.refl _ (by simp)
  have := r0.place_c (v := inp 0) (by simp [tv_verts, InV]) (by simp) (by simp [tv_pred, tpred])
    (by simp; omega)
  simpa using this

/-- `p_s(T(L,H)) ≤ H + 3` for every `L ≥ 1`, `H ≥ 1`. -/
theorem feasible_slide_succ (_hL : 1 ≤ L) (hH : 1 ≤ H) :
    Feasible (transformerDag L H) true (H + 3) :=
  ⟨{inp L}, by simp [transformerDag],
    (start_keep (by omega)).trans (chain_keep hH le_rfl L le_rfl)⟩

/-- `p_s(T(1,H)) ≤ H + 2`: the input is re-placed for every head. -/
theorem feasible_slide_one (hH : 1 ≤ H) : Feasible (transformerDag 1 H) true (H + 2) := by
  have hK : H + 2 ≤ H + 2 := le_rfl
  have r1 := heads_fresh (L := 1) (H := H) (K := H + 2) le_rfl hK H le_rfl
  have hc : ((Finset.range H).image (aa 0)).card ≤ H := by
    have := Finset.card_image_le (s := Finset.range H) (f := aa 0)
    simp only [Finset.card_range] at this
    exact this
  have r2 := r1.place_c (v := inp 0) (by simp [tv_verts, InV]) (by simp [Finset.mem_image])
    (by simp [tv_pred, tpred]) (by omega)
  have r3 := (r2.trans (mid_keep (L := 1) (H := H) (K := H + 2) (b := 0) (by omega) hH (by omega)))
  have r4 := r3.trans (tail2 (L := 1) (H := H) (K := H + 2) (b := 0) (by omega) (by omega))
  exact ⟨{inp (0 + 1)}, by simp [transformerDag], r4⟩

end transformer

end Formal.Stats.TransformerPebbling
