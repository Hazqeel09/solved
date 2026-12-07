import Formal.Stats.TransformerPebbling.Result4
import Formal.Stats.TransformerPebbling.Series
import Formal.Stats.TransformerPebbling.OneShotUpper

/-!
# `T(L, H)` is a single-sink DAG and every `inp c` (`c < L`) is a cut vertex
-/

namespace Formal.Stats.TransformerPebbling

open TV Dag

/-- A position function strictly increasing along edges. -/
def tpos : TV → ℕ
  | inp n => 10 * n
  | ln b => 10 * b + 1
  | qq b _ => 10 * b + 2
  | kk b _ => 10 * b + 2
  | vv b _ => 10 * b + 2
  | aa b _ => 10 * b + 3
  | oo b => 10 * b + 4
  | yy b => 10 * b + 5
  | hh b => 10 * b + 6
  | uu b => 10 * b + 7
  | gg b => 10 * b + 8
  | dd b => 10 * b + 9

theorem tpos_lt {H : ℕ} {u v : TV} (h : u ∈ tpred H v) : tpos u < tpos v := by
  cases v with
  | inp n =>
    cases n with
    | zero => simp [tpred] at h
    | succ n =>
      simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp [tpos] <;> omega
  | oo b =>
    simp only [tpred, Finset.mem_image] at h
    obtain ⟨j, _, rfl⟩ := h; simp [tpos]
  | aa b j =>
    simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [tpos]
  | yy b =>
    simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [tpos]
  | _ => simp only [tpred, Finset.mem_singleton] at h; subst h; simp [tpos]

section chains

variable {L H : ℕ}

abbrev TR (L H : ℕ) := Relation.TransGen (transformerDag L H).R

theorem sgl {u v : TV} (h : u ∈ tpred H v) : TR L H u v :=
  Relation.TransGen.single (show (transformerDag L H).R u v from h)

/-- block index of a vertex (`inp n` has block `n`). -/
@[simp] def tblk : TV → ℕ
  | inp n => n
  | ln b => b
  | qq b _ => b
  | kk b _ => b
  | vv b _ => b
  | aa b _ => b
  | oo b => b
  | yy b => b
  | hh b => b
  | uu b => b
  | gg b => b
  | dd b => b

theorem toNext (hH : 1 ≤ H) {v : TV} (hv : InV L H v) (hn : ∀ n, v ≠ inp n) :
    TR L H v (inp (tblk v + 1)) := by
  have hH' : 0 < H := hH
  cases v with
  | inp n => exact absurd rfl (hn n)
  | dd b => exact sgl (by simp [tpred])
  | gg b => exact (sgl (by simp [tpred] : gg b ∈ tpred H (dd b))).trans (sgl (by simp [tpred]))
  | uu b =>
    exact (sgl (by simp [tpred] : uu b ∈ tpred H (gg b))).trans
      ((sgl (by simp [tpred] : gg b ∈ tpred H (dd b))).trans (sgl (by simp [tpred])))
  | hh b =>
    exact (sgl (by simp [tpred] : hh b ∈ tpred H (uu b))).trans
      ((sgl (by simp [tpred] : uu b ∈ tpred H (gg b))).trans
        ((sgl (by simp [tpred] : gg b ∈ tpred H (dd b))).trans (sgl (by simp [tpred]))))
  | yy b => exact sgl (by simp [tpred])
  | oo b => exact (sgl (by simp [tpred] : oo b ∈ tpred H (yy b))).trans (sgl (by simp [tpred]))
  | aa b j =>
    simp only [InV] at hv
    exact (sgl (show aa b j ∈ tpred H (oo b) from
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hv.2, rfl⟩)).trans
      ((sgl (by simp [tpred] : oo b ∈ tpred H (yy b))).trans (sgl (by simp [tpred])))
  | qq b j =>
    simp only [InV] at hv
    exact (sgl (by simp [tpred] : qq b j ∈ tpred H (aa b j))).trans
      ((sgl (show aa b j ∈ tpred H (oo b) from
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hv.2, rfl⟩)).trans
      ((sgl (by simp [tpred] : oo b ∈ tpred H (yy b))).trans (sgl (by simp [tpred]))))
  | kk b j =>
    simp only [InV] at hv
    exact (sgl (by simp [tpred] : kk b j ∈ tpred H (aa b j))).trans
      ((sgl (show aa b j ∈ tpred H (oo b) from
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hv.2, rfl⟩)).trans
      ((sgl (by simp [tpred] : oo b ∈ tpred H (yy b))).trans (sgl (by simp [tpred]))))
  | vv b j =>
    simp only [InV] at hv
    exact (sgl (by simp [tpred] : vv b j ∈ tpred H (aa b j))).trans
      ((sgl (show aa b j ∈ tpred H (oo b) from
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hv.2, rfl⟩)).trans
      ((sgl (by simp [tpred] : oo b ∈ tpred H (yy b))).trans (sgl (by simp [tpred]))))
  | ln b =>
    exact (sgl (by simp [tpred] : ln b ∈ tpred H (qq b 0))).trans
      ((sgl (by simp [tpred] : qq b 0 ∈ tpred H (aa b 0))).trans
      ((sgl (show aa b 0 ∈ tpred H (oo b) from
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hH', rfl⟩)).trans
      ((sgl (by simp [tpred] : oo b ∈ tpred H (yy b))).trans (sgl (by simp [tpred])))))

theorem fromPrev (hH : 1 ≤ H) {v : TV} (hv : InV L H v) (hn : ∀ n, v ≠ inp n) :
    TR L H (inp (tblk v)) v := by
  have hH' : 0 < H := hH
  have toY : TR L H (inp (tblk v)) (yy (tblk v)) := sgl (by simp [tpred, tblk])
  cases v with
  | inp n => exact absurd rfl (hn n)
  | ln b => exact sgl (by simp [tpred])
  | qq b j => exact (sgl (by simp [tpred] : inp b ∈ tpred H (ln b))).trans (sgl (by simp [tpred]))
  | kk b j => exact (sgl (by simp [tpred] : inp b ∈ tpred H (ln b))).trans (sgl (by simp [tpred]))
  | vv b j => exact (sgl (by simp [tpred] : inp b ∈ tpred H (ln b))).trans (sgl (by simp [tpred]))
  | aa b j =>
    exact (sgl (by simp [tpred] : inp b ∈ tpred H (ln b))).trans
      ((sgl (by simp [tpred] : ln b ∈ tpred H (qq b j))).trans (sgl (by simp [tpred])))
  | oo b =>
    exact (sgl (by simp [tpred] : inp b ∈ tpred H (ln b))).trans
      ((sgl (by simp [tpred] : ln b ∈ tpred H (qq b 0))).trans
      ((sgl (by simp [tpred] : qq b 0 ∈ tpred H (aa b 0))).trans
        (sgl (show aa b 0 ∈ tpred H (oo b) from
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hH', rfl⟩))))
  | yy b => exact toY
  | hh b => exact toY.trans (sgl (by simp [tpred]))
  | uu b => exact (toY.trans (sgl (by simp [tpred] : yy b ∈ tpred H (hh b)))).trans (sgl (by simp [tpred]))
  | gg b =>
    exact ((toY.trans (sgl (by simp [tpred] : yy b ∈ tpred H (hh b)))).trans
      (sgl (by simp [tpred] : hh b ∈ tpred H (uu b)))).trans (sgl (by simp [tpred]))
  | dd b =>
    exact (((toY.trans (sgl (by simp [tpred] : yy b ∈ tpred H (hh b)))).trans
      (sgl (by simp [tpred] : hh b ∈ tpred H (uu b)))).trans
      (sgl (by simp [tpred] : uu b ∈ tpred H (gg b)))).trans (sgl (by simp [tpred]))

theorem inp_step (hH : 1 ≤ H) {b : ℕ} (hb : b < L) : TR L H (inp b) (inp (b + 1)) := by
  have := toNext (L := L) hH (v := yy b) (by simp [InV, hb]) (by simp)
  exact (sgl (by simp [tpred] : inp b ∈ tpred H (yy b))).trans (by simpa [tblk] using this)

theorem inp_chain (hH : 1 ≤ H) {a b : ℕ} (hab : a < b) (hb : b ≤ L) : TR L H (inp a) (inp b) := by
  induction b, hab using Nat.le_induction with
  | base => exact inp_step hH (by omega)
  | succ b hab ih => exact (ih (by omega)).trans (inp_step hH (by omega))


theorem tr_tpos {a b : TV} (h : TR L H a b) : tpos a < tpos b := by
  induction h with
  | single h => exact tpos_lt h
  | tail _ h2 ih => exact lt_trans ih (tpos_lt h2)

theorem pred_ge {c : ℕ} {u v : TV} (hv : 10 * c < tpos v) (h : u ∈ tpred H v) :
    10 * c ≤ tpos u := by
  cases v with
  | inp n =>
    cases n with
    | zero => simp [tpred] at h
    | succ n =>
      simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [tpos] at hv
      rcases h with rfl | rfl <;> simp [tpos] <;> omega
  | oo b =>
    simp only [tpred, Finset.mem_image] at h
    obtain ⟨j, _, rfl⟩ := h; simp [tpos] at hv ⊢; omega
  | aa b j =>
    simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at h
    simp only [tpos] at hv
    rcases h with rfl | rfl | rfl <;> simp [tpos] <;> omega
  | yy b =>
    simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at h
    simp only [tpos] at hv
    rcases h with rfl | rfl <;> simp [tpos] <;> omega
  | _ =>
    simp only [tpred, Finset.mem_singleton] at h
    subst h; simp [tpos] at hv ⊢; omega

theorem transformer_wf (L H : ℕ) : Wf (transformerDag L H) := by
  refine ⟨fun v hv u hu => (transformer_restr L L H).pred_mem v hv u hu, ⟨tpos, fun v _ u hu =>
    tpos_lt hu⟩, ?_⟩
  exact (preSet H L).finite_toSet.subset (fun x hx => by
    simpa [mem_preSet] using (show InV L H x from hx))

theorem transformer_singleSink (hH : 1 ≤ H) : SingleSink (transformerDag L H) where
  toWf := transformer_wf L H
  sink_mem := show InV L H (inp L) by simp [InV]
  anc := by
    intro v hv
    by_cases hi : ∃ n, v = inp n
    · obtain ⟨n, rfl⟩ := hi
      have hn : n ≤ L := hv
      rcases Nat.lt_or_ge n L with h | h
      · exact Or.inr (inp_chain hH h le_rfl)
      · exact Or.inl (by simp [transformerDag]; omega)
    · push Not at hi
      have h1 := toNext hH hv hi
      have hb : tblk v < L := by
        have hv' : InV L H v := hv
        cases v <;> first | exact absurd rfl (hi _) | (simp only [InV, tblk] at hv' ⊢; omega)
      rcases Nat.lt_or_ge (tblk v + 1) L with h | h
      · exact Or.inr (h1.trans (inp_chain hH h le_rfl))
      · have : tblk v + 1 = L := by omega
        rw [this] at h1; exact Or.inr h1

theorem transformer_isCut (hH : 1 ≤ H) {c : ℕ} (hc : c < L) :
    IsCut (transformerDag L H) (inp c) where
  m_mem := show InV L H (inp c) by simp [InV]; omega
  m_ne := by simp [transformerDag]; omega
  cover := by
    intro v hv
    by_cases hi : ∃ n, v = inp n
    · obtain ⟨n, rfl⟩ := hi
      have hn : n ≤ L := hv
      rcases lt_trichotomy n c with h | h | h
      · exact Or.inr (Or.inl (inp_chain hH h (by omega)))
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inr (inp_chain hH h hn))
    · push Not at hi
      have hb : tblk v < L := by
        have hv' : InV L H v := hv
        cases v <;> first | exact absurd rfl (hi _) | (simp only [InV, tblk] at hv' ⊢; omega)
      rcases Nat.lt_or_ge (tblk v) c with h | h
      · refine Or.inr (Or.inl ?_)
        have h1 := toNext hH hv hi
        rcases Nat.lt_or_ge (tblk v + 1) c with h' | h'
        · exact h1.trans (inp_chain hH h' (by omega))
        · have : tblk v + 1 = c := by omega
          rw [this] at h1; exact h1
      · refine Or.inr (Or.inr ?_)
        have h1 := fromPrev hH hv hi
        rcases Nat.lt_or_ge c (tblk v) with h' | h'
        · exact (inp_chain hH h' (by omega)).trans h1
        · have : tblk v = c := by omega
          rw [this] at h1; exact h1
  nocross := by
    intro u v h1 h2 huv
    have a1 : tpos u < 10 * c := by simpa [tpos] using tr_tpos h1
    have a2 : 10 * c < tpos v := by simpa [tpos] using tr_tpos h2
    have := pred_ge (H := H) (c := c) (u := u) (v := v) a2 huv
    omega
end chains

end Formal.Stats.TransformerPebbling
