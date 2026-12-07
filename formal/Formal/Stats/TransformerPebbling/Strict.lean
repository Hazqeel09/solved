import Formal.Stats.TransformerPebbling.Cut
import Formal.Stats.TransformerPebbling.Decomp3

/-!
# Strictness of the series sandwich (Result 1): `T(1,1)` at `x_0` and `T(2,1)` at `x_1`
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

theorem Dag.Reach.lift2' {V : Type*} [DecidableEq V] {G : Dag V} {m : V} {sl : Bool}
    {P : Finset V → Prop} {D : Finset V} (h : Reach (G2 G m) sl {m} P {m} D) :
    Reach G sl ∅ (fun X => P X ∧ m ∈ X) {m} D := by
  induction h with
  | refl hC => exact Reach.refl _ ⟨hC, by simp⟩
  | @step D E hr hs hE ih =>
    have hm : m ∈ D := hr.keep_sub (by simp) (Finset.mem_singleton_self m)
    have hmE : m ∈ E := (hr.step hs hE).keep_sub (by simp) (Finset.mem_singleton_self m)
    exact ih.step (hs.lift2 hm) ⟨hE, hmE⟩

open Classical in
/-- Pinned lower bound: with `x_0` pinned (counted), `p_pin ≥ H + 3`. -/
theorem lb_pinned {L H : ℕ} (hH : 1 ≤ H) (hL : 1 ≤ L) {sl : Bool} {k : ℕ}
    (h : FeasiblePin (G2 (transformerDag L H) (inp 0)) sl (inp 0) k) : H + 3 ≤ k := by
  obtain ⟨D, hD, hr⟩ := h
  have r1 := hr.lift2'
  have r0 : Reach (transformerDag L H) sl ∅
      (fun X : Finset TV => X = ∅ ∨ (X.card ≤ k ∧ inp 0 ∈ X)) ∅ ∅ := Reach.refl _ (Or.inl rfl)
  have r2 := r0.place (v := inp 0) (by simp [tv_verts, InV]) (by simp) (by simp [tv_pred, tpred])
    (Or.inr (by
      have := r1.start_P.1
      simpa using this.1))
  have r3 := r2.trans (r1.mono (fun X hX => Or.inr hX))
  obtain ⟨f, Tm, T, V, j, h0, hst, hP, hTm, hy0, hy1, hj, hVT, hS, ha0, ha1, hx, hc⟩ :=
    exists_head hH r3 (b := 0) (d := L - 1) (by
      rw [show 0 + (L - 1) + 1 = L by omega]; exact hD)
  rcases hP V (by omega) with he | ⟨hk, hin⟩
  · have : qq 0 j ∈ f V := hS (by simp [headSet])
    rw [he] at this; simp at this
  · have hsub : insert (inp 0) (headSet H 0 j) ⊆ f V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hin
      · exact hS hx
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [headSet]), card_headSet hj] at this
    omega


theorem G2_zero_eq {L H : ℕ} (hH : 1 ≤ H) (hL : 1 ≤ L) :
    G2 (transformerDag L H) (inp 0) = transformerDag L H := by
  have hc := transformer_isCut (L := L) hH (c := 0) (by omega)
  have hW := transformer_wf L H
  have hmem : ∀ v, v ∈ (G2 (transformerDag L H) (inp 0)).verts ↔ InV L H v := by
    intro v
    constructor
    · rintro ⟨hv, _⟩; exact hv
    · intro hv
      refine ⟨hv, ?_⟩
      rcases hc.cover v hv with h | h | h
      · exact Or.inl h
      · exact absurd (tr_tpos h) (by simp [tpos])
      · exact Or.inr h
  have hp : ∀ v, (G2 (transformerDag L H) (inp 0)).pred v = tpred H v := by
    intro v
    by_cases hv : v = inp 0
    · subst hv; rw [G2_pred_m]; simp [tpred]
    · rw [G2_pred_ne v hv]; rfl
  show (⟨_, _, _⟩ : Dag TV) = ⟨_, _, _⟩
  congr
  · ext v; exact hmem v
  · funext v; exact hp v

theorem feasiblePin_T11 : FeasiblePin (transformerDag 1 1) true (inp 0) 4 := by
  have r0 : Reach (transformerDag 1 1) true {inp 0} (fun X : Finset TV => X.card ≤ 4) {inp 0}
      {inp 0} := Reach.refl _ (by decide)
  have r1 := r0.place (v := ln 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by decide)
  have r2 := r1.place (v := qq 0 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by decide)
  have r3 := r2.place (v := kk 0 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by decide)
  have r4 := r3.slide rfl (u := ln 0) (v := vv 0 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp) (by decide)
  have r5 := r4.slide rfl (u := qq 0 0) (v := aa 0 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred, Finset.subset_iff]) (by simp) (by decide)
  have r6 := r5.remove (u := kk 0 0) (by simp) (by simp) (by decide)
  have r7 := r6.remove (u := vv 0 0) (by simp) (by simp) (by decide)
  have r8 := r7.slide rfl (u := aa 0 0) (v := oo 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp) (by decide)
  have r9 := r8.slide rfl (u := oo 0) (v := yy 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred, Finset.subset_iff]) (by simp) (by decide)
  have r10 := r9.place (v := hh 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by decide)
  have r11 := r10.slide rfl (u := hh 0) (v := uu 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp) (by decide)
  have r12 := r11.slide rfl (u := uu 0) (v := gg 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp) (by decide)
  have r13 := r12.slide rfl (u := gg 0) (v := dd 0) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred]) (by simp) (by decide)
  have r14 := r13.slide rfl (u := dd 0) (v := inp 1) (by simp [tv_verts, InV]) (by simp)
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred, Finset.subset_iff]) (by simp) (by decide)
  exact ⟨_, by simp [transformerDag], r14⟩


/-- Series sandwich is strict at `x_0` of `T(1,1)`: `p_s = 3` while `p_s,pin(G2; x_0) = 4`. -/
theorem pinned_T11 :
    IsLeast {k | FeasiblePin (G2 (transformerDag 1 1) (inp 0)) true (inp 0) k} 4 := by
  rw [G2_zero_eq (by omega) (by omega)]
  refine ⟨feasiblePin_T11, fun k hk => ?_⟩
  have := lb_pinned (L := 1) (H := 1) (by omega) (by omega) (sl := true) (k := k)
    (by rw [G2_zero_eq (by omega) (by omega)]; exact hk)
  omega

theorem strict_upper_T11 :
    pebblingNumber (transformerDag 1 1) true = 3 ∧
      pinnedNumber (G2 (transformerDag 1 1) (inp 0)) true (inp 0) = 4 ∧
      pebblingNumber (transformerDag 1 1) true <
        max (pebblingNumber (G1 (transformerDag 1 1) (inp 0)) true)
          (pinnedNumber (G2 (transformerDag 1 1) (inp 0)) true (inp 0)) := by
  have h3 := pebblingNumber_transformer_slide 1 1 le_rfl le_rfl
  have h4 : pinnedNumber (G2 (transformerDag 1 1) (inp 0)) true (inp 0) = 4 :=
    pinned_T11.csInf_eq
  refine ⟨by simpa using h3, h4, ?_⟩
  rw [h4]; simp at h3; omega

/-! ### Shift isomorphism onto the upper block -/

/-- Shift all indices by one block. -/
def tshift : TV → TV
  | inp n => inp (n + 1)
  | ln b => ln (b + 1)
  | qq b j => qq (b + 1) j
  | kk b j => kk (b + 1) j
  | vv b j => vv (b + 1) j
  | aa b j => aa (b + 1) j
  | oo b => oo (b + 1)
  | yy b => yy (b + 1)
  | hh b => hh (b + 1)
  | uu b => uu (b + 1)
  | gg b => gg (b + 1)
  | dd b => dd (b + 1)

theorem tshift_inj : Function.Injective tshift := by
  intro a b h
  cases a <;> cases b <;> simp [tshift] at h <;> simp [h]

theorem tshift_pred (H : ℕ) {v : TV} (hv : v ≠ inp 0) :
    tpred H (tshift v) = (tpred H v).image tshift := by
  cases v with
  | inp n =>
    cases n with
    | zero => exact absurd rfl hv
    | succ n => simp [tpred, tshift, Finset.image_insert]
  | oo b =>
    simp only [tpred, tshift]
    rw [Finset.image_image]; rfl
  | _ => simp [tpred, tshift, Finset.image_insert]

theorem Dag.Reach.map_inj {V V' : Type*} [DecidableEq V] [DecidableEq V'] {G : Dag V}
    {G' : Dag V'} (ψ : V → V') (hψ : Function.Injective ψ) (hv : ∀ v ∈ G.verts, ψ v ∈ G'.verts)
    (hp : ∀ v ∈ G.verts, G'.pred (ψ v) ⊆ (G.pred v).image ψ)
    (hp' : ∀ v ∈ G.verts, ∀ u ∈ G.pred v, ψ u ∈ G'.pred (ψ v)) {sl : Bool}
    {P P' : Finset V → Prop} {P'' : Finset V' → Prop}
    (hP : ∀ X, P X → P'' (X.image ψ)) {C D : Finset V} (h : Reach G sl ∅ P C D) :
    Reach G' sl ∅ P'' (C.image ψ) (D.image ψ) := by
  induction h with
  | refl hC => exact Reach.refl _ (hP _ hC)
  | @step D E hr hs hE ih =>
    cases hs with
    | place v hv' hn hpd =>
      rw [Finset.image_insert]
      exact ih.step (Step.place _ _ (hv v hv') (fun h => hn (by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.mp h
        rwa [← hψ e]))
        ((hp v hv').trans (Finset.image_subset_image hpd))) (by
          have := hP _ hE; rwa [Finset.image_insert] at this)
    | remove u hu hk =>
      rw [Finset.image_erase hψ]
      exact ih.step (Step.remove _ _ (Finset.mem_image_of_mem _ hu) (Finset.notMem_empty _)) (by
        have := hP _ hE; rwa [Finset.image_erase hψ] at this)
    | slide u v hsl hv' hn hu hpd hk =>
      rw [Finset.image_insert, Finset.image_erase hψ]
      exact ih.step (Step.slide _ _ _ hsl (hv v hv') (fun h => hn (by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.mp h
        rwa [← hψ e])) (hp' v hv' u hu)
        ((hp v hv').trans (Finset.image_subset_image hpd)) (Finset.notMem_empty _)) (by
          have := hP _ hE; rwa [Finset.image_insert, Finset.image_erase hψ] at this)


theorem G1_T21 {H : ℕ} (hH : 1 ≤ H) : G1 (transformerDag 2 H) (inp 1) = transformerDag 1 H := by
  have hv : ∀ v, v ∈ (G1 (transformerDag 2 H) (inp 1)).verts ↔ InV 1 H v := by
    intro v
    constructor
    · rintro ⟨hv, h | h⟩
      · subst h; simp [InV]
      · have ht := tr_tpos h
        have hv' : InV 2 H v := hv
        cases v <;> simp [tpos, InV] at hv' ht ⊢ <;> omega
    · intro hv
      have hv2 : InV 2 H v := by
        cases v <;> simp [InV] at hv ⊢ <;> omega
      refine ⟨hv2, ?_⟩
      by_cases hi : ∃ n, v = inp n
      · obtain ⟨n, rfl⟩ := hi
        have : n ≤ 1 := hv
        rcases Nat.lt_or_ge n 1 with h | h
        · exact Or.inr (inp_chain (L := 2) hH h (by omega))
        · exact Or.inl (by rw [show n = 1 by omega])
      · push Not at hi
        have hb : tblk v = 0 := by
          cases v <;> first | exact absurd rfl (hi _) | (simp [InV, tblk] at hv ⊢; omega)
        have := toNext (L := 2) hH hv2 hi
        rw [hb] at this
        exact Or.inr this
  show (⟨_, _, _⟩ : Dag TV) = ⟨_, _, _⟩
  congr
  · ext v; exact hv v

theorem feasible_G2_T21 {H : ℕ} (hH : 1 ≤ H) : Feasible (G2 (transformerDag 2 H) (inp 1)) true (H + 2) := by
  obtain ⟨D, hD, hr⟩ := feasible_slide_one (H := H) hH
  have hc := transformer_isCut (L := 2) hH (c := 1) (by omega)
  have hW := transformer_wf 2 H
  have hmap := Dag.Reach.map_inj (G := transformerDag 1 H) (G' := G2 (transformerDag 2 H) (inp 1))
    tshift tshift_inj (P := fun X : Finset TV => X.card ≤ H + 2) (P' := fun _ => True)
    (P'' := fun X : Finset TV => X.card ≤ H + 2) ?_ ?_ ?_ (fun X hX => by
      rwa [Finset.card_image_of_injective _ tshift_inj]) hr
  · refine ⟨D.image tshift, ?_, hmap⟩
    exact Finset.mem_image.mpr ⟨inp 1, hD, rfl⟩
  · intro v hv
    have hv' : InV 1 H v := hv
    have hv2 : InV 2 H (tshift v) := by
      cases v <;> simp [InV, tshift] at hv' ⊢ <;> omega
    refine ⟨hv2, ?_⟩
    by_cases hi : ∃ n, v = inp n
    · obtain ⟨n, rfl⟩ := hi
      have : n ≤ 1 := hv'
      rcases Nat.lt_or_ge n 1 with h | h
      · have : n = 0 := by omega
        subst this; exact Or.inl rfl
      · have : n = 1 := by omega
        subst this; exact Or.inr (inp_step (L := 2) hH (by omega))
    · push Not at hi
      have hb : tblk v = 0 := by
        cases v <;> first | exact absurd rfl (hi _) | (simp [InV, tblk] at hv' ⊢; omega)
      have hn : ∀ n, tshift v ≠ inp n := by
        intro n; cases v <;> simp [tshift] at hi ⊢
      have := fromPrev (L := 2) hH hv2 hn
      have hb' : tblk (tshift v) = 1 := by
        cases v <;> simp [tshift, tblk] at hb ⊢ <;> omega
      rw [hb'] at this
      exact Or.inr this
  · intro v hv
    by_cases h0 : v = inp 0
    · subst h0
      show (G2 (transformerDag 2 H) (inp 1)).pred (inp 1) ⊆ _
      rw [G2_pred_m]; exact Finset.empty_subset _
    · have hne : tshift v ≠ inp 1 := by
        intro e; apply h0; exact tshift_inj (by simpa [tshift] using e)
      show (G2 (transformerDag 2 H) (inp 1)).pred (tshift v) ⊆ _
      rw [G2_pred_ne _ hne]
      show tpred H (tshift v) ⊆ _
      rw [tshift_pred H h0]
      exact Finset.Subset.refl _
  · intro v hv u hu
    by_cases h0 : v = inp 0
    · subst h0; simp [tv_pred, tpred] at hu
    · have hne : tshift v ≠ inp 1 := by
        intro e; apply h0; exact tshift_inj (by simpa [tshift] using e)
      show tshift u ∈ (G2 (transformerDag 2 H) (inp 1)).pred (tshift v)
      rw [G2_pred_ne _ hne]
      show tshift u ∈ tpred H (tshift v)
      rw [tshift_pred H h0]
      exact Finset.mem_image_of_mem _ hu

/-- Series sandwich is strict at `x_1` of `T(2,1)`: `G1` is `T(1,1)` (`p_s = 3`), `G2` is a copy
of `T(1,1)` (`p_s ≤ 3`), and `p_s(T(2,1)) = 4`. -/
theorem strict_lower_T21 :
    pebblingNumber (G1 (transformerDag 2 1) (inp 1)) true = 3 ∧
      pebblingNumber (G2 (transformerDag 2 1) (inp 1)) true ≤ 3 ∧
      pebblingNumber (transformerDag 2 1) true = 4 ∧
      max (pebblingNumber (G1 (transformerDag 2 1) (inp 1)) true)
        (pebblingNumber (G2 (transformerDag 2 1) (inp 1)) true) <
          pebblingNumber (transformerDag 2 1) true := by
  have h1 : pebblingNumber (G1 (transformerDag 2 1) (inp 1)) true = 3 := by
    rw [G1_T21 le_rfl]; simpa using pebblingNumber_transformer_slide 1 1 le_rfl le_rfl
  have h2 : pebblingNumber (G2 (transformerDag 2 1) (inp 1)) true ≤ 3 :=
    Nat.sInf_le (feasible_G2_T21 (H := 1) le_rfl)
  have h4 : pebblingNumber (transformerDag 2 1) true = 4 := by
    simpa using pebblingNumber_transformer_slide 2 1 (by omega) le_rfl
  refine ⟨h1, h2, h4, ?_⟩
  rw [h1, h4]; omega

end Formal.Stats.TransformerPebbling
