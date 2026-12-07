import Formal.Stats.TransformerPebbling.OneShotUpper
import Formal.Stats.TransformerPebbling.OneShot

/-!
# Result 3, residual chains `R(L, m)`: `p_s = 2`, `p = 3`, `π_s = 2`, `π = 3`
-/

namespace Formal.Stats.TransformerPebbling

open Dag

open scoped Classical

/-- Vertices of residual chains: `x n` is `x_n`, `f i k` is the `k`-th vertex of the path `f_i`. -/
inductive RV : Type
  | x (n : ℕ)
  | f (i k : ℕ)
  deriving DecidableEq

open RV

/-- `x_{i+1} = x_i + f_i`, `f_i` a path of `m` vertices starting at a child of `x_i`. -/
def rpred (m : ℕ) : RV → Finset RV
  | x 0 => ∅
  | x (n + 1) => {x n, f n (m - 1)}
  | f i 0 => {x i}
  | f i (k + 1) => {f i k}

def InR (L m : ℕ) : RV → Prop
  | x n => n ≤ L
  | f i k => i < L ∧ k < m

/-- The residual chain `R(L, m)`, sink `x_L`. -/
def residualDag (L m : ℕ) : Dag RV := ⟨{v | InR L m v}, rpred m, x L⟩

theorem r_verts {L m : ℕ} {v : RV} : v ∈ (residualDag L m).verts ↔ InR L m v := Iff.rfl
theorem r_pred {L m : ℕ} {v : RV} : (residualDag L m).pred v = rpred m v := rfl

section pebbling

variable {L m : ℕ}

/-- Lower bound: the move that pebbles the sink needs its two distinct predecessors. -/
theorem residual_lower (hL : 1 ≤ L) (hm : 1 ≤ m) {sl : Bool} {k : ℕ} {D : Finset RV}
    (h : Reach (residualDag L m) sl ∅ (fun C => C.card ≤ k) ∅ D) (hD : x L ∈ D) :
    2 ≤ k ∧ (sl = false → 3 ≤ k) := by
  obtain ⟨C, E, hs, h1, h2, hPC, hPE⟩ := h.exists_put hD (Finset.notMem_empty _)
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  obtain ⟨-, hp, hput⟩ := hs.put h1 h2
  have hpair : ({x n, f n (m - 1)} : Finset RV) ⊆ C := hp
  have hc : 2 ≤ C.card := by
    have := Finset.card_le_card hpair
    rwa [Finset.card_pair (by simp)] at this
  have hPC' : C.card ≤ k := hPC
  refine ⟨by omega, fun hsl => ?_⟩
  rcases hput with e | ⟨hs', _⟩
  · have hPE' : E.card ≤ k := hPE
    rw [e, Finset.card_insert_of_notMem h1] at hPE'
    omega
  · simp [hsl] at hs'

theorem residual_path {i : ℕ} (hi : i < L) (hm : 1 ≤ m) :
    ∀ k, k < m → Reach (residualDag L m) true ∅ (fun X : Finset RV => X.card ≤ 2) {x i}
      (insert (f i k) {x i}) := by
  intro k
  induction k with
  | zero =>
    intro _
    have r0 : Reach (residualDag L m) true ∅ (fun X : Finset RV => X.card ≤ 2) {x i} {x i} :=
      Reach.refl _ (by simp)
    have hm' : 0 < m := hm
    exact r0.place (by simp [r_verts, InR, hi, hm']) (by simp) (by simp [r_pred, rpred])
      (by simp)
  | succ k ih =>
    intro hk
    have := (ih (by omega)).slide rfl (u := f i k) (v := f i (k + 1))
      (by simp [r_verts, InR, hi, hk]) (by simp) (by simp [r_pred, rpred])
      (by simp [r_pred, rpred]) (by simp)
      (by exact le_trans (card_slide_le (f i (k + 1)) (by simp)) (by exact Finset.card_le_two))
    refine this.cast ?_
    ext y
    by_cases hy : y = f i (k + 1) ∨ y = f i k ∨ y = x i
    · rcases hy with rfl | rfl | rfl <;> simp
    · push Not at hy; simp [hy]

theorem residual_block {i : ℕ} (hi : i < L) (hm : 1 ≤ m) :
    Reach (residualDag L m) true ∅ (fun X : Finset RV => X.card ≤ 2) {x i} {x (i + 1)} := by
  have p := residual_path hi hm (m - 1) (by omega)
  have s := p.slide rfl (u := f i (m - 1)) (v := x (i + 1)) (by simp [r_verts, InR, hi])
    (by simp) (by simp [r_pred, rpred]) (by intro y hy; simp [r_pred, rpred] at hy ⊢; tauto) (by simp)
    (le_trans (card_slide_le (x (i + 1)) (by simp)) (Finset.card_le_two))
  have s' := s.remove (u := x i) (by simp) (by simp)
    (le_trans (Finset.card_erase_le) (by exact s.start_P.2))
  refine s'.cast ?_
  ext y
  by_cases hy : y = x (i + 1) ∨ y = f i (m - 1) ∨ y = x i
  · rcases hy with rfl | rfl | rfl <;> simp
  · push Not at hy; simp [hy]

theorem residual_chain (hm : 1 ≤ m) :
    ∀ n ≤ L, Reach (residualDag L m) true ∅ (fun X : Finset RV => X.card ≤ 2) {x 0} {x n} := by
  intro n
  induction n with
  | zero => intro _; exact Reach.refl _ (by simp)
  | succ n ih => intro hn; exact (ih (by omega)).trans (residual_block (by omega) hm)

theorem residual_feasible_slide (hm : 1 ≤ m) : Feasible (residualDag L m) true 2 := by
  have r0 : Reach (residualDag L m) true ∅ (fun X : Finset RV => X.card ≤ 2) ∅ ∅ :=
    Reach.refl _ (by simp)
  have r1 := r0.place (v := x 0) (by simp [r_verts, InR]) (by simp) (by simp [r_pred, rpred])
    (by simp)
  have r2 := (r1.cast (show insert (x 0) (∅ : Finset RV) = {x 0} by simp)).trans
    (residual_chain hm L le_rfl)
  exact ⟨{x L}, by simp [residualDag], r2⟩

/-- Result 3 (residual chain, recompute): `p_s(R(L,m)) = 2` and `p(R(L,m)) = 3`. -/
theorem residual_pebbling (hL : 1 ≤ L) (hm : 1 ≤ m) :
    IsLeast {k | Feasible (residualDag L m) true k} 2 ∧
      IsLeast {k | Feasible (residualDag L m) false k} 3 := by
  refine ⟨⟨residual_feasible_slide hm, fun k hk => ?_⟩,
    ⟨(residual_feasible_slide hm).sl_to_nosl, fun k hk => ?_⟩⟩
  · obtain ⟨D, hD, hr⟩ := hk
    exact (residual_lower hL hm hr hD).1
  · obtain ⟨D, hD, hr⟩ := hk
    exact (residual_lower hL hm hr hD).2 rfl

end pebbling

theorem dead_intro' {L m : ℕ} {D : Finset RV} {u : RV} (hne : u ≠ x L)
    (h : ∀ z, InR L m z → u ∈ rpred m z → z ∈ D) : Dead (residualDag L m) D u :=
  ⟨hne, fun z hz huz => h z hz huz⟩

section oneshot

variable {L m K : ℕ} {sl : Bool}

def preR (m i : ℕ) : Finset RV :=
  (Finset.range (i + 1)).image x ∪ ((Finset.range i) ×ˢ (Finset.range m)).image (fun p => f p.1 p.2)

theorem mem_preR {m i : ℕ} {v : RV} : v ∈ preR m i ↔ InR i m v := by
  cases v <;> simp [preR, InR]

def rset (i : ℕ) (E : Finset RV) : ℕ → Finset RV
  | 0 => E
  | k + 1 => insert (f i k) (rset i E k)

theorem mem_rset {i : ℕ} {E : Finset RV} {k : ℕ} {v : RV} :
    v ∈ rset i E k ↔ v ∈ E ∨ ∃ j < k, v = f i j := by
  induction k with
  | zero => simp [rset]
  | succ k ih =>
    simp only [rset, Finset.mem_insert, ih]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inr ⟨k, by omega, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hjk : j = k
        · subst hjk; exact Or.inl h
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)

macro "rtac" : tactic => `(tactic| (intro z hz huz; rcases z with n | ⟨i', k'⟩ <;>
  first
  | (cases n <;> simp_all [rpred, InR] <;> omega)
  | (cases k' <;> simp_all [rpred, InR] <;> omega)))

theorem sim_residual_block {i : ℕ} (hi : i < L) (hm : 1 ≤ m) (hK : 2 ≤ K)
    (hs : sl = true ∨ 3 ≤ K) (h : Sim (residualDag L m) sl K (preR m i) {x i}) :
    Sim (residualDag L m) sl K (preR m (i + 1)) {x (i + 1)} := by
  have hm' : 0 < m := hm
  have hfresh : ∀ j, f i j ∉ preR m i := by intro j; simp [mem_preR, InR]
  have b1 := h.place (v := f i 0) (by simp [r_verts, InR, hi, hm']) (hfresh 0)
    (by simp [r_pred, rpred]) (by simp; omega)
  have path : ∀ k, k < m → Sim (residualDag L m) sl K (rset i (preR m i) (k + 1))
      (insert (f i k) {x i}) := by
    intro k
    induction k with
    | zero => intro _; exact b1
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have two : (insert (f i k) {x i} : Finset RV).card ≤ 2 := by
        simpa using Finset.card_insert_le (f i k) ({x i} : Finset RV)
      have := ih'.slide' (u := f i k) (v := f i (k + 1)) (by simp [r_verts, InR, hi, hk])
        (by simp only [mem_rset, mem_preR, InR]; simp)
        (by simp [r_pred, rpred]) (by simp [r_pred, rpred])
        (dead_intro' (by simp) (by rtac)) (by
          rcases hs with hs | hs
          · exact Or.inl hs
          · exact Or.inr (by omega))
      refine this.cast rfl ?_
      ext y
      by_cases hy : y = f i (k + 1) ∨ y = f i k ∨ y = x i
      · rcases hy with rfl | rfl | rfl <;> simp
      · push Not at hy; simp [hy]
  have last := path (m - 1) (by omega)
  have two : (insert (f i (m - 1)) {x i} : Finset RV).card ≤ 2 := by
    simpa using Finset.card_insert_le (f i (m - 1)) ({x i} : Finset RV)
  have s := last.slide' (u := f i (m - 1)) (v := x (i + 1)) (by simp [r_verts, InR, hi])
    (by simp only [mem_rset, mem_preR, InR]; simp)
    (by simp [r_pred, rpred]) (by
      intro y hy
      simp only [r_pred, rpred, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp)
    (dead_intro' (by simp) (by rtac)) (by
      rcases hs with hs | hs
      · exact Or.inl hs
      · exact Or.inr (by omega))
  have s' := s.cast rfl (show insert (x (i + 1)) (Finset.erase (insert (f i (m - 1)) ({x i} : Finset RV)) (f i (m - 1)))
      = ({x i, x (i + 1)} : Finset RV) by
    ext y
    by_cases hy : y = x (i + 1) ∨ y = f i (m - 1) ∨ y = x i
    · rcases hy with rfl | rfl | rfl <;> simp
    · push Not at hy; simp [hy])
  have t := s'.remove (u := x i) (by simp) (dead_intro' (by simp; omega) (by
    intro z hz huz
    rcases z with n | ⟨i', k'⟩
    · cases n with
      | zero => simp [rpred] at huz
      | succ n =>
        simp [rpred] at huz
        subst huz; simp
    · cases k' with
      | zero =>
        simp [rpred] at huz
        subst huz
        simp only [Finset.mem_insert, mem_rset]
        exact Or.inr (Or.inr ⟨0, by omega, rfl⟩)
      | succ k => simp [rpred] at huz))
  refine t.cast ?_ ?_
  · ext y
    simp only [Finset.mem_insert, mem_rset, mem_preR]
    cases y <;> simp [InR] <;> omega
  · ext y
    by_cases hy : y = x (i + 1) ∨ y = x i
    · rcases hy with rfl | rfl <;> simp
    · push Not at hy; simp [hy]


theorem sim_residual_chain (hL : 1 ≤ L) (hm : 1 ≤ m) (hK : 2 ≤ K) (hs : sl = true ∨ 3 ≤ K) :
    ∀ n ≤ L, Sim (residualDag L m) sl K (preR m n) {x n} := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 := Sim.start (G := residualDag L m) (sl := sl) (k := K) (by omega) (v := x 0)
      (by simp [r_verts, InR]) (by simp [r_pred, rpred]) (by simp [residualDag]; omega)
    refine h0.cast ?_ rfl
    ext y; rw [mem_preR]; cases y <;> simp [InR]
  | succ n ih => intro hn; exact sim_residual_block (by omega) hm hK hs (ih (by omega))

/-- Result 3 (residual chain, one-shot): `π_s(R(L,m)) = 2` and `π(R(L,m)) = 3`
(`π ≥ p` supplies the lower bounds). -/
theorem residual_oneshot (hL : 1 ≤ L) (hm : 1 ≤ m) :
    IsLeast {k | OneShotFeasible (residualDag L m) true (fun _ => 1) k} 2 ∧
      IsLeast {k | OneShotFeasible (residualDag L m) false (fun _ => 1) k} 3 := by
  have hsink : (residualDag L m).sink ∈ (residualDag L m).verts := by simp [residualDag, InR]
  refine ⟨⟨?_, fun k hk => ?_⟩, ⟨?_, fun k hk => ?_⟩⟩
  · exact (sim_residual_chain (sl := true) hL hm le_rfl (Or.inl rfl) L le_rfl).feasible
      (fun v => mem_preR)
  · obtain ⟨D, hD, hr⟩ := oneshot_ge_recompute hsink hk
    exact (residual_lower hL hm hr hD).1
  · exact (sim_residual_chain (sl := false) hL hm (by omega) (Or.inr le_rfl) L le_rfl).feasible
      (fun v => mem_preR)
  · obtain ⟨D, hD, hr⟩ := oneshot_ge_recompute hsink hk
    exact (residual_lower hL hm hr hD).2 rfl

end oneshot

end Formal.Stats.TransformerPebbling
