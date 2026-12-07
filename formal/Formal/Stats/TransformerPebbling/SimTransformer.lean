import Formal.Stats.TransformerPebbling.Sim
import Formal.Stats.TransformerPebbling.Transformer

/-!
# Result 4, one-shot upper bound: `π_s(T(L,H)) ≤ H + 3` and `π(T(L,H)) ≤ H + 4`

The order keeps `h` live for all heads but the last (whose `v` consumes `h`), see PROOF.md.
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

open scoped Classical

theorem dead_intro {L H : ℕ} {D : Finset TV} {u : TV} (hne : u ≠ inp L)
    (h : ∀ z, InV L H z → u ∈ tpred H z → z ∈ D) : Dead (transformerDag L H) D u :=
  ⟨hne, fun z hz huz => h z hz huz⟩

macro "dtac" : tactic => `(tactic| (intro z hz huz; cases z <;> first | (simp_all [tpred]; done) | (rename_i n; cases n <;> simp_all [tpred]; done)))

section heads

variable {L H K : ℕ} {sl : Bool}

/-- A head that does not consume `h` (peak `|C| + 3`). -/
theorem simHeadKeep {b j : ℕ} (hb : b < L) (hj : j < H) {D C : Finset TV}
    (h : Sim (transformerDag L H) sl K D C) (hln : ln b ∈ C)
    (f1 : qq b j ∉ D) (f2 : kk b j ∉ D) (f3 : vv b j ∉ D) (f4 : aa b j ∉ D)
    (hc : C.card + 3 ≤ K) (hs : sl = true ∨ C.card + 4 ≤ K) :
    Sim (transformerDag L H) sl K (insert (aa b j) (insert (vv b j) (insert (kk b j)
      (insert (qq b j) D)))) (insert (aa b j) C) := by
  have hCD : ∀ x ∈ C, x ∈ D := fun x hx => h.sub hx
  have g1 : qq b j ∉ C := fun x => f1 (hCD _ x)
  have g2 : kk b j ∉ C := fun x => f2 (hCD _ x)
  have g3 : vv b j ∉ C := fun x => f3 (hCD _ x)
  have g4 : aa b j ∉ C := fun x => f4 (hCD _ x)
  have c1 := card_ins (qq b j) C
  have c2 := card_ins (kk b j) (insert (qq b j) C)
  have c3 := card_ins (vv b j) (insert (kk b j) (insert (qq b j) C))
  have s1 := h.place (v := qq b j) (by simp [tv_verts, InV, hb, hj]) f1
    (by simpa [tv_pred, tpred] using hln) (by omega)
  have s2 := s1.place (v := kk b j) (by simp [tv_verts, InV, hb, hj]) (by simp [f2])
    (by simp [tv_pred, tpred, hln]) (by omega)
  have s3 := s2.place (v := vv b j) (by simp [tv_verts, InV, hb, hj]) (by simp [f3])
    (by simp [tv_pred, tpred, hln])
    (by omega)
  have s4 := s3.slide' (u := qq b j) (v := aa b j) (by simp [tv_verts, InV, hb, hj])
    (by simp [f4]) (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (dead_intro (by simp) (by dtac)) (by
      rcases hs with hs | hs
      · exact Or.inl hs
      · exact Or.inr (by omega))
  have s5 := s4.remove (u := kk b j) (by simp)
    (dead_intro (by simp) (by dtac))
  have s6 := s5.remove (u := vv b j) (by simp)
    (dead_intro (by simp) (by dtac))
  refine s6.cast rfl ?_
  ext x
  by_cases hx4 : x = qq b j ∨ x = kk b j ∨ x = vv b j ∨ x = aa b j
  · rcases hx4 with rfl | rfl | rfl | rfl <;> simp [g1, g2, g3, g4]
  · push Not at hx4
    simp [hx4]


/-- The last head consumes `h` (the `v` is obtained by sliding `h`): peak `|C| + 2`. -/
theorem simHeadLast {b j : ℕ} (hb : b < L) (hj : j < H) {D C : Finset TV}
    (h : Sim (transformerDag L H) sl K D C) (hln : ln b ∈ C)
    (f1 : qq b j ∉ D) (f2 : kk b j ∉ D) (f3 : vv b j ∉ D) (f4 : aa b j ∉ D)
    (hall : ∀ i, i < H → i ≠ j → qq b i ∈ D ∧ kk b i ∈ D ∧ vv b i ∈ D)
    (hc : C.card + 2 ≤ K) (hs : sl = true ∨ C.card + 3 ≤ K) :
    Sim (transformerDag L H) sl K (insert (aa b j) (insert (vv b j) (insert (kk b j)
      (insert (qq b j) D)))) (insert (aa b j) (C.erase (ln b))) := by
  have hCD : ∀ x ∈ C, x ∈ D := fun x hx => h.sub hx
  have g1 : qq b j ∉ C := fun x => f1 (hCD _ x)
  have g2 : kk b j ∉ C := fun x => f2 (hCD _ x)
  have g3 : vv b j ∉ C := fun x => f3 (hCD _ x)
  have g4 : aa b j ∉ C := fun x => f4 (hCD _ x)
  have c1 := card_ins (qq b j) C
  have c2 := card_ins (kk b j) (insert (qq b j) C)
  have s1 := h.place (v := qq b j) (by simp [tv_verts, InV, hb, hj]) f1
    (by simpa [tv_pred, tpred] using hln) (by omega)
  have s2 := s1.place (v := kk b j) (by simp [tv_verts, InV, hb, hj]) (by simp [f2])
    (by simp [tv_pred, tpred, hln]) (by omega)
  have s3 := s2.slide' (u := ln b) (v := vv b j) (by simp [tv_verts, InV, hb, hj])
    (by simp [f3]) (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred, hln])
    (dead_intro (by simp) (by
      intro z hz huz
      rcases z with n | b' | ⟨b', i⟩ | ⟨b', i⟩ | ⟨b', i⟩ | ⟨b', i⟩ | b' | b' | b' | b' | b' | b'
      · cases n <;> simp_all [tpred]
      · simp_all [tpred]
      · simp [tpred] at huz
        subst huz
        simp only [InV] at hz
        by_cases hij : i = j
        · subst hij; simp
        · have := hall i hz.2 hij; simp [this]
      · simp [tpred] at huz
        subst huz
        simp only [InV] at hz
        by_cases hij : i = j
        · subst hij; simp
        · have := hall i hz.2 hij; simp [this]
      · simp [tpred] at huz
        subst huz
        simp only [InV] at hz
        by_cases hij : i = j
        · subst hij; simp
        · have := hall i hz.2 hij; simp [this]
      all_goals simp_all [tpred])) (by
      rcases hs with hs | hs
      · exact Or.inl hs
      · exact Or.inr (by have := card_ins (kk b j) (insert (qq b j) C); omega))
  have s4 := s3.slide' (u := qq b j) (v := aa b j) (by simp [tv_verts, InV, hb, hj])
    (by simp [f4]) (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (dead_intro (by simp) (by dtac)) (by
      rcases hs with hs | hs
      · exact Or.inl hs
      · refine Or.inr ?_
        have := Finset.card_le_card (Finset.subset_insert (vv b j)
          ((insert (kk b j) (insert (qq b j) C)).erase (ln b)))
        have c3 := card_slide_le (u := ln b) (D := insert (kk b j) (insert (qq b j) C)) (vv b j) (by simp [hln])
        have c1 := card_ins (qq b j) C
        have c2 := card_ins (kk b j) (insert (qq b j) C)
        omega)
  have s5 := s4.remove (u := kk b j) (by simp) (dead_intro (by simp) (by dtac))
  have s6 := s5.remove (u := vv b j) (by simp) (dead_intro (by simp) (by dtac))
  refine s6.cast rfl ?_
  ext x
  by_cases hx4 : x = qq b j ∨ x = kk b j ∨ x = vv b j ∨ x = aa b j ∨ x = ln b
  · rcases hx4 with rfl | rfl | rfl | rfl | rfl <;> simp [g1, g2, g3, g4]
  · push Not at hx4
    simp [hx4]


/-- The tail of a block: `o`, `y`, then the MLP path and the next block input; the previous
block's `x`, the `a`'s and `y` are dropped as soon as they are dead. -/
theorem simTail {b : ℕ} (hb : b < L) (hH : 1 ≤ H) {D : Finset TV}
    (h : Sim (transformerDag L H) sl K D (insert (inp b) ((Finset.range H).image (aa b))))
    (hln : ln b ∈ D) (f1 : oo b ∉ D) (f2 : yy b ∉ D)
    (hK : H + 3 ≤ K) (hs : sl = true ∨ H + 4 ≤ K) :
    Sim (transformerDag L H) sl K (insert (yy b) (insert (oo b) D)) {yy b} := by
  set A : Finset TV := (Finset.range H).image (aa b) with hA
  have hAc : A.card ≤ H := by
    have := Finset.card_image_le (s := Finset.range H) (f := aa b)
    simp only [Finset.card_range] at this
    exact this
  have hcC : (insert (inp b) A).card ≤ H + 1 := le_trans (card_ins _ _) (by omega)
  have a0 : aa b 0 ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hH, rfl⟩
  have hsub : ∀ x ∈ A, x ∈ D := fun x hx => h.sub (Finset.mem_insert_of_mem hx)
  have t1 := h.slide' (u := aa b 0) (v := oo b) (by simp [tv_verts, InV, hb]) f1
    (by simp [tv_pred, tpred, hA, Finset.mem_image]; exact hH)
    (by
      intro x hx
      simp only [tv_pred, tpred, hA] at hx
      exact Finset.mem_insert_of_mem hx)
    (dead_intro (by simp) (by dtac))
    (by rcases hs with hs | hs
        · exact Or.inl hs
        · exact Or.inr (by omega))
  have t2 := t1.remove_set (A.erase (aa b 0)) (by
      intro x hx
      have := Finset.mem_erase.mp hx
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨this.1, Finset.mem_insert_of_mem this.2⟩))
    (by
      intro u hu
      obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact dead_intro (by simp) (by dtac))
  have e2 : insert (oo b) ((insert (inp b) A).erase (aa b 0)) \ A.erase (aa b 0) =
      {inp b, oo b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, hA,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1 | ⟨h1, h2 | h2⟩, h3⟩
      · exact Or.inr h1
      · exact Or.inl h2
      · exfalso; apply h3; obtain ⟨i, hi, rfl⟩ := h2; exact ⟨h1, i, hi, rfl⟩
    · rintro (rfl | rfl)
      · refine ⟨Or.inr ⟨by simp, Or.inl rfl⟩, ?_⟩; simp
      · exact ⟨Or.inl rfl, by simp⟩
  rw [e2] at t2
  have c2 : ({inp b, oo b} : Finset TV).card ≤ 2 := Finset.card_le_two
  have t3 := t2.slide' (u := oo b) (v := yy b) (by simp [tv_verts, InV, hb]) (by simp [f2])
    (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp)
    (dead_intro (by simp) (by dtac))
    (by rcases hs with hs | hs
        · exact Or.inl hs
        · exact Or.inr (by omega))
  have t4 := t3.remove (u := inp b) (by simp) (dead_intro (by
      intro e
      have := congrArg (fun t => match t with | inp n => n | _ => 0) e
      simp at this; omega) (by
      intro z hz huz
      rcases z with n | b' | ⟨b', i⟩ | ⟨b', i⟩ | ⟨b', i⟩ | ⟨b', i⟩ | b' | b' | b' | b' | b' | b'
      · cases n <;> simp_all [tpred]
      · simp [tpred] at huz; subst huz; simp [hln]
      all_goals simp_all [tpred]))
  have e4 : (insert (yy b) (Finset.erase ({inp b, oo b} : Finset TV) (oo b))).erase (inp b) = {yy b} := by
    ext x
    by_cases hx : x = yy b ∨ x = inp b ∨ x = oo b
    · rcases hx with rfl | rfl | rfl <;> simp
    · push Not at hx
      simp [hx]
  rw [e4] at t4
  exact t4

/-- The MLP half of a block: from `{y}` to `{x_next}`. -/
theorem simTail2 {b : ℕ} (hb : b < L) {D : Finset TV}
    (t4 : Sim (transformerDag L H) sl K D {yy b})
    (f3 : hh b ∉ D) (f4 : uu b ∉ D)
    (f5 : gg b ∉ D) (f6 : dd b ∉ D) (f7 : inp (b + 1) ∉ D)
    (hK : 3 ≤ K) (hs : sl = true ∨ 3 ≤ K) :
    Sim (transformerDag L H) sl K (insert (inp (b + 1)) (insert (dd b) (insert (gg b)
      (insert (uu b) (insert (hh b) D))))) {inp (b + 1)} := by
  have c4 : ({yy b} : Finset TV).card ≤ 1 := by simp
  have u1 := t4.place (v := hh b) (by simp [tv_verts, InV, hb]) (by simp [f3])
    (by simp [tv_pred, tpred]) (by omega)
  have two : ∀ x y : TV, ({x, y} : Finset TV).card ≤ 2 := fun x y => Finset.card_le_two
  have hsl : ∀ x y : TV, sl = true ∨ ({x, y} : Finset TV).card + 1 ≤ K := fun x y => by
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (by have := two x y; omega)
  have u1' := u1.cast rfl (show insert (hh b) ({yy b} : Finset TV) = {hh b, yy b} by
    ext x; simp [or_comm])
  have u2 := u1'.slide' (u := hh b) (v := uu b) (by simp [tv_verts, InV, hb]) (by simp [f4])
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred])
    (dead_intro (by simp) (by dtac)) (hsl _ _)
  have u2' := u2.cast rfl (show insert (uu b) (({hh b, yy b} : Finset TV).erase (hh b)) =
      {uu b, yy b} by
    ext x
    by_cases hx : x = uu b ∨ x = yy b ∨ x = hh b
    · rcases hx with rfl | rfl | rfl <;> simp
    · push Not at hx; simp [hx])
  have u3 := u2'.slide' (u := uu b) (v := gg b) (by simp [tv_verts, InV, hb]) (by simp [f5])
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred])
    (dead_intro (by simp) (by dtac)) (hsl _ _)
  have u3' := u3.cast rfl (show insert (gg b) (({uu b, yy b} : Finset TV).erase (uu b)) =
      {gg b, yy b} by
    ext x
    by_cases hx : x = gg b ∨ x = yy b ∨ x = uu b
    · rcases hx with rfl | rfl | rfl <;> simp
    · push Not at hx; simp [hx])
  have u4 := u3'.slide' (u := gg b) (v := dd b) (by simp [tv_verts, InV, hb]) (by simp [f6])
    (by simp [tv_pred, tpred]) (by simp [tv_pred, tpred])
    (dead_intro (by simp) (by dtac)) (hsl _ _)
  have u4' := u4.cast rfl (show insert (dd b) (({gg b, yy b} : Finset TV).erase (gg b)) =
      {dd b, yy b} by
    ext x
    by_cases hx : x = dd b ∨ x = yy b ∨ x = gg b
    · rcases hx with rfl | rfl | rfl <;> simp
    · push Not at hx; simp [hx])
  have u5 := u4'.slide' (u := dd b) (v := inp (b + 1)) (by simp [tv_verts, InV, hb]) (by simp [f7])
    (by simp [tv_pred, tpred]) (by
      intro x hx
      simp only [tv_pred, tpred, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp)
    (dead_intro (by simp) (by dtac)) (hsl _ _)
  have u5' := u5.cast rfl (show insert (inp (b + 1)) (({dd b, yy b} : Finset TV).erase (dd b)) =
      {inp (b + 1), yy b} by
    ext x
    by_cases hx : x = inp (b + 1) ∨ x = yy b ∨ x = dd b
    · rcases hx with rfl | rfl | rfl <;> simp
    · push Not at hx; simp [hx])
  have u6 := u5'.remove (u := yy b) (by simp) (dead_intro (by simp) (by
      intro z hz huz
      rcases z with n | b' | ⟨b', i⟩ | ⟨b', i⟩ | ⟨b', i⟩ | ⟨b', i⟩ | b' | b' | b' | b' | b' | b'
      · cases n <;> simp_all [tpred]
      all_goals simp_all [tpred]))
  refine u6.cast rfl ?_
  ext x
  by_cases hx : x = inp (b + 1) ∨ x = yy b
  · rcases hx with rfl | rfl <;> simp
  · push Not at hx; simp [hx]

end heads

end Formal.Stats.TransformerPebbling
