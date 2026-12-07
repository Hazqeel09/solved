import Formal.Stats.TransformerPebbling.SimTransformer

namespace Formal.Stats.TransformerPebbling

open TV Dag

open scoped Classical

/-- The vertices of `T(b, H)` as a `Finset`. -/
def preSet (H b : ℕ) : Finset TV :=
  (Finset.range (b + 1)).image inp ∪ (Finset.range b).image ln ∪
  ((Finset.range b) ×ˢ (Finset.range H)).image (fun p => qq p.1 p.2) ∪
  ((Finset.range b) ×ˢ (Finset.range H)).image (fun p => kk p.1 p.2) ∪
  ((Finset.range b) ×ˢ (Finset.range H)).image (fun p => vv p.1 p.2) ∪
  ((Finset.range b) ×ˢ (Finset.range H)).image (fun p => aa p.1 p.2) ∪
  (Finset.range b).image oo ∪ (Finset.range b).image yy ∪ (Finset.range b).image hh ∪
  (Finset.range b).image uu ∪ (Finset.range b).image gg ∪ (Finset.range b).image dd

theorem mem_preSet {H b : ℕ} {x : TV} : x ∈ preSet H b ↔ InV b H x := by
  cases x <;> simp [preSet, InV] <;> omega

/-- The first `j` heads of block `b` added on top of `E`. -/
def hdset (b : ℕ) (E : Finset TV) : ℕ → Finset TV
  | 0 => E
  | j + 1 => insert (aa b j) (insert (vv b j) (insert (kk b j) (insert (qq b j) (hdset b E j))))

theorem mem_hdset {b : ℕ} {E : Finset TV} {j : ℕ} {x : TV} :
    x ∈ hdset b E j ↔ x ∈ E ∨ ∃ i < j, (x = qq b i ∨ x = kk b i ∨ x = vv b i ∨ x = aa b i) := by
  induction j with
  | zero => simp [hdset]
  | succ j ih =>
    simp only [hdset, Finset.mem_insert, ih]
    constructor
    · rintro (h | h | h | h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨j, by omega, Or.inr (Or.inr (Or.inr h))⟩
      · exact Or.inr ⟨j, by omega, Or.inr (Or.inr (Or.inl h))⟩
      · exact Or.inr ⟨j, by omega, Or.inr (Or.inl h)⟩
      · exact Or.inr ⟨j, by omega, Or.inl h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · by_cases hij : i = j
        · subst hij
          rcases h with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, h⟩))))

section blocks

variable {L H K : ℕ} {sl : Bool}

theorem hd_fresh {b : ℕ} {E : Finset TV}
    (hE : ∀ i, qq b i ∉ E ∧ kk b i ∉ E ∧ vv b i ∉ E ∧ aa b i ∉ E) (j : ℕ) :
    qq b j ∉ hdset b E j ∧ kk b j ∉ hdset b E j ∧ vv b j ∉ hdset b E j ∧
      aa b j ∉ hdset b E j := by
  simp only [mem_hdset]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (h | ⟨i, hi, h⟩)
  · exact (hE j).1 h
  · rcases h with h | h | h | h <;> simp at h <;> omega
  · exact (hE j).2.1 h
  · rcases h with h | h | h | h <;> simp at h <;> omega
  · exact (hE j).2.2.1 h
  · rcases h with h | h | h | h <;> simp at h <;> omega
  · exact (hE j).2.2.2 h
  · rcases h with h | h | h | h <;> simp at h <;> omega

theorem sim_heads {b H' : ℕ} (hb : b < L) (hK : H' + 1 + 3 ≤ K)
    (hs : sl = true ∨ H' + 1 + 4 ≤ K) {E : Finset TV}
    (hE : ∀ i, qq b i ∉ E ∧ kk b i ∉ E ∧ vv b i ∉ E ∧ aa b i ∉ E)
    (s1 : Sim (transformerDag L (H' + 1)) sl K E (insert (ln b) {inp b})) :
    ∀ j ≤ H', Sim (transformerDag L (H' + 1)) sl K (hdset b E j)
      (insert (ln b) (insert (inp b) ((Finset.range j).image (aa b)))) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact s1.cast rfl (by simp)
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hcard : (insert (ln b) (insert (inp b) ((Finset.range j).image (aa b)))).card ≤ j + 2 := by
      have := card_ins (inp b) ((Finset.range j).image (aa b))
      have := card_ins (ln b) (insert (inp b) ((Finset.range j).image (aa b)))
      have := Finset.card_image_le (s := Finset.range j) (f := aa b)
      simp only [Finset.card_range] at this
      omega
    obtain ⟨g1, g2, g3, g4⟩ := hd_fresh hE j
    have step := simHeadKeep (L := L) (H := H' + 1) (K := K) (sl := sl) (b := b) (j := j) hb
      (by omega) ih' (by simp) g1 g2 g3 g4
      (by omega) (by rcases hs with hs | hs
                     · exact Or.inl hs
                     · exact Or.inr (by omega))
    refine step.cast rfl ?_
    rw [Finset.range_add_one, Finset.image_insert, Finset.insert_comm (aa b j) (ln b),
      Finset.insert_comm (aa b j) (inp b)]

theorem final_set {b H' : ℕ} :
    insert (inp (b + 1)) (insert (dd b) (insert (gg b) (insert (uu b) (insert (hh b)
      (insert (yy b) (insert (oo b) (hdset b (insert (ln b) (preSet (H' + 1) b)) (H' + 1)))))))) =
      preSet (H' + 1) (b + 1) := by
  ext x
  rw [mem_preSet]
  simp only [Finset.mem_insert, mem_hdset, mem_preSet]
  cases x <;> simp [InV] <;> omega

/-- One block of the one-shot schedule: from `{x_b}` to `{x_{b+1}}` with all earlier vertices
computed (peak `H + 3`, or `H + 4` without sliding). -/
theorem sim_block {b : ℕ} (hb : b < L) (hH : 1 ≤ H) (hK : H + 3 ≤ K)
    (hs : sl = true ∨ H + 4 ≤ K)
    (h : Sim (transformerDag L H) sl K (preSet H b) {inp b}) :
    Sim (transformerDag L H) sl K (preSet H (b + 1)) {inp (b + 1)} := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  have hln : ln b ∉ preSet (H' + 1) b := by simp [mem_preSet, InV]
  have s1 := h.place (v := ln b) (by simp [tv_verts, InV, hb]) hln
    (by simp [tv_pred, tpred]) (by simp; omega)
  have hE : ∀ i, qq b i ∉ insert (ln b) (preSet (H' + 1) b) ∧
      kk b i ∉ insert (ln b) (preSet (H' + 1) b) ∧ vv b i ∉ insert (ln b) (preSet (H' + 1) b) ∧
      aa b i ∉ insert (ln b) (preSet (H' + 1) b) := by
    intro i; simp [mem_preSet, InV]
  have heads := sim_heads hb hK hs hE s1 H' le_rfl
  have hcard : (insert (ln b) (insert (inp b) ((Finset.range H').image (aa b)))).card ≤ H' + 2 := by
    have := card_ins (inp b) ((Finset.range H').image (aa b))
    have := card_ins (ln b) (insert (inp b) ((Finset.range H').image (aa b)))
    have := Finset.card_image_le (s := Finset.range H') (f := aa b)
    simp only [Finset.card_range] at this
    omega
  obtain ⟨g1, g2, g3, g4⟩ := hd_fresh hE H'
  have hall : ∀ i, i < H' + 1 → i ≠ H' →
      qq b i ∈ hdset b (insert (ln b) (preSet (H' + 1) b)) H' ∧
      kk b i ∈ hdset b (insert (ln b) (preSet (H' + 1) b)) H' ∧
      vv b i ∈ hdset b (insert (ln b) (preSet (H' + 1) b)) H' := by
    intro i hi hne
    simp only [mem_hdset]
    refine ⟨Or.inr ⟨i, by omega, Or.inl rfl⟩, Or.inr ⟨i, by omega, Or.inr (Or.inl rfl)⟩,
      Or.inr ⟨i, by omega, Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have last := simHeadLast (L := L) (H := H' + 1) (K := K) (sl := sl) hb (by omega) heads
    (by simp) g1 g2 g3 g4 hall (by omega)
    (by rcases hs with hs | hs
        · exact Or.inl hs
        · exact Or.inr (by omega))
  have last' := last.cast (show _ = hdset b (insert (ln b) (preSet (H' + 1) b)) (H' + 1) from rfl)
    (show insert (aa b H') ((insert (ln b) (insert (inp b) ((Finset.range H').image (aa b)))).erase
        (ln b)) = insert (inp b) ((Finset.range (H' + 1)).image (aa b)) by
      rw [Finset.range_add_one, Finset.image_insert]
      ext x
      by_cases hx : x = aa b H' ∨ x = inp b ∨ x = ln b
      · rcases hx with rfl | rfl | rfl <;> simp
      · push Not at hx; simp [hx])
  have hlnD : ln b ∈ hdset b (insert (ln b) (preSet (H' + 1) b)) (H' + 1) := by
    simp [mem_hdset]
  have tail1 := simTail (L := L) (H := H' + 1) (K := K) (sl := sl) hb (by omega) last' hlnD
    (by simp [mem_hdset, mem_preSet, InV])
    (by simp [mem_hdset, mem_preSet, InV]) hK hs
  have tail2 := simTail2 (L := L) (H := H' + 1) (K := K) (sl := sl) hb tail1
    (by simp [mem_hdset, mem_preSet, InV]) (by simp [mem_hdset, mem_preSet, InV])
    (by simp [mem_hdset, mem_preSet, InV]) (by simp [mem_hdset, mem_preSet, InV])
    (by simp [mem_hdset, mem_preSet, InV]) (by omega) (Or.inr (by omega))
  refine tail2.cast ?_ rfl
  have := final_set (b := b) (H' := H')
  simpa [Finset.insert_comm] using this


theorem sim_chain (hL : 1 ≤ L) (hH : 1 ≤ H) (hK : H + 3 ≤ K) (hs : sl = true ∨ H + 4 ≤ K) :
    ∀ n ≤ L, Sim (transformerDag L H) sl K (preSet H n) {inp n} := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 := Sim.start (G := transformerDag L H) (sl := sl) (k := K) (by omega)
      (v := inp 0) (by simp [tv_verts, InV]) (by simp [tv_pred, tpred])
      (by simp [transformerDag]; omega)
    refine h0.cast ?_ rfl
    ext x; rw [mem_preSet]; cases x <;> simp [InV]
  | succ n ih => intro hn; exact sim_block (by omega) hH hK hs (ih (by omega))

/-- Result 4 (one-shot upper bound): `π_s(T(L,H)) ≤ H + 3` and `π(T(L,H)) ≤ H + 4`. -/
theorem oneshot_transformer_upper (hL : 1 ≤ L) (hH : 1 ≤ H) :
    OneShotFeasible (transformerDag L H) true (fun _ => 1) (H + 3) ∧
      OneShotFeasible (transformerDag L H) false (fun _ => 1) (H + 4) := by
  constructor
  · exact (sim_chain (sl := true) hL hH le_rfl (Or.inl rfl) L le_rfl).feasible
      (fun v => mem_preSet)
  · exact (sim_chain (sl := false) hL hH (by omega) (Or.inr le_rfl) L le_rfl).feasible
      (fun v => mem_preSet)

end blocks

end Formal.Stats.TransformerPebbling
