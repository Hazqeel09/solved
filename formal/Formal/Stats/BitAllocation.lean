import Mathlib
import Formal.Stats.LagrangeDual

/-!
# Integer bit allocation as a multiple-choice knapsack

Formalization of `results/mixed-precision-bit-allocation/PROOF.md`, sections 2 and 3
(see `results/mixed-precision-bit-allocation/FORMALIZATION.md` for the dictionary).

Model. A layer is a finite set of options `(cost, distortion) : ℕ × ℝ` (a `Finset`, so identical
options are merged); a selection `x : Fin m → ℕ × ℝ` picks one option per layer;
`OPT O B : WithTop ℝ` is the minimum distortion over selections of cost `≤ B` (`⊤` if none).
The lower convex hull of a layer (collinear points kept) is represented by its defining
properties (`IsHull`), and the hull greedy by the order `lyr` in which layers are advanced
(`IsChain`; any tie-breaking that keeps each layer's edges in order). Pieces ported from
`Arah/BitAllocation.lean` (read-only source) are credited at their definitions.
-/

namespace Formal.Stats.BitAllocation

open Finset BigOperators

/-! ## Model -/

/-- A selection picks one option `(cost, distortion)` in each layer. -/
abbrev Sel (m : ℕ) := Fin m → ℕ × ℝ

/-- Selections of the instance `O` (layer `i` has option set `O i`). -/
def sel {m : ℕ} (O : Fin m → Finset (ℕ × ℝ)) : Finset (Sel m) := Fintype.piFinset O

/-- Total cost `C`. -/
def cost {m : ℕ} (x : Sel m) : ℕ := ∑ i, (x i).1

/-- Total distortion `D`. -/
def dist {m : ℕ} (x : Sel m) : ℝ := ∑ i, (x i).2

/-- `OPT(B)`: the minimum distortion over selections of cost `≤ B`, `+∞` if there is none. -/
noncomputable def OPT {m : ℕ} (O : Fin m → Finset (ℕ × ℝ)) (B : ℕ) : WithTop ℝ :=
  ((sel O).filter fun x => cost x ≤ B).inf fun x => ((dist x : ℝ) : WithTop ℝ)

/-- Cheapest cost of a layer (`0` for an empty layer, which is excluded by hypotheses). -/
noncomputable def minCost (s : Finset (ℕ × ℝ)) : ℕ := sInf (Prod.fst '' (s : Set (ℕ × ℝ)))

/-- `C0`: the sum of the cheapest costs. -/
noncomputable def C0 {m : ℕ} (O : Fin m → Finset (ℕ × ℝ)) : ℕ := ∑ i, minCost (O i)

/-- A pruned option: minimal in the componentwise order (nothing else has no larger cost and
no larger distortion). -/
def IsPruned (s : Finset (ℕ × ℝ)) (q : ℕ × ℝ) : Prop := q ∈ s ∧ ∀ q' ∈ s, q' ≤ q → q' = q

/-- A layer is convex when every pruned option lies on the lower convex hull, i.e. minimises
`d + lam c` over the layer for some `lam ≥ 0`. -/
def LayerConvex (s : Finset (ℕ × ℝ)) : Prop :=
  ∀ q, IsPruned s q → ∃ lam : ℝ, 0 ≤ lam ∧ ∀ q' ∈ s, q.2 + lam * q.1 ≤ q'.2 + lam * q'.1

/-- Slope of hull edge `e` (from vertex `e` to vertex `e+1`). -/
noncomputable def slope (H : ℕ → ℕ × ℝ) (e : ℕ) : ℝ :=
  ((H e).2 - (H (e + 1)).2) / (((H (e + 1)).1 : ℝ) - (H e).1)

/-- `H 0, ..., H n` is the lower convex hull of the option set `O` with collinear points kept:
vertices are options, cost strictly increasing, distortion strictly decreasing, slopes
non-increasing, every option lies on or above the envelope (vertex `j` minimises `d + lam c` for
`lam` between the slope out of and into it), and every pruned option on the envelope is a
vertex. -/
structure IsHull (O : Finset (ℕ × ℝ)) (n : ℕ) (H : ℕ → ℕ × ℝ) : Prop where
  mem : ∀ j ≤ n, H j ∈ O
  cost_lt : ∀ j < n, (H j).1 < (H (j + 1)).1
  dist_lt : ∀ j < n, (H (j + 1)).2 < (H j).2
  anti : ∀ e e', e ≤ e' → e' < n → slope H e' ≤ slope H e
  env : ∀ j ≤ n, ∀ lam : ℝ, 0 ≤ lam → (j < n → slope H j ≤ lam) →
    (0 < j → lam ≤ slope H (j - 1)) → ∀ q ∈ O, (H j).2 + lam * (H j).1 ≤ q.2 + lam * q.1
  complete : ∀ q, IsPruned O q →
    (∃ lam : ℝ, 0 ≤ lam ∧ ∀ q' ∈ O, q.2 + lam * q.1 ≤ q'.2 + lam * q'.1) → ∃ j ≤ n, H j = q

/-- Number of times layer `i` was advanced among the first `k` steps of the order `lyr`. -/
def posOf {m : ℕ} (lyr : ℕ → Fin m) (k : ℕ) (i : Fin m) : ℕ :=
  ((range k).filter fun j => lyr j = i).card

/-- Slope of the edge applied at (0-indexed) step `k`, i.e. `lam_{k+1}`. -/
noncomputable def stepSl {m : ℕ} (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (k : ℕ) : ℝ :=
  slope (H (lyr k)) (posOf lyr k (lyr k))

/-- The hull greedy: `lyr 0, ..., lyr (S-1)` is the sequence of layers advanced (all hull edges
of all layers, in slope-descending order with any tie-breaking that keeps each layer's edges in
order; the manuscript's tie-break by layer and position is one such order). -/
structure IsChain {m : ℕ} (n : Fin m → ℕ) (H : Fin m → ℕ → ℕ × ℝ) (S : ℕ)
    (lyr : ℕ → Fin m) : Prop where
  room : ∀ k < S, posOf lyr k (lyr k) < n (lyr k)
  anti : ∀ k, k + 1 < S → stepSl H lyr (k + 1) ≤ stepSl H lyr k
  full : ∀ i, posOf lyr S i = n i

/-- The `k`-th greedy state `x^k`. -/
def stateSel {m : ℕ} (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (k : ℕ) : Sel m :=
  fun i => H i (posOf lyr k i)

/-- `C_k`. -/
def stC {m : ℕ} (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (k : ℕ) : ℕ := cost (stateSel H lyr k)

/-- `D_k`. -/
def stD {m : ℕ} (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (k : ℕ) : ℝ := dist (stateSel H lyr k)

/-- `lam_{k+1}` (with `lam_{S+1} = 0`). -/
noncomputable def lamNext {m : ℕ} (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (S k : ℕ) : ℝ :=
  if k < S then stepSl H lyr k else 0

/-! ## Basic facts on `posOf` -/

lemma posOf_succ {m : ℕ} (lyr : ℕ → Fin m) (k : ℕ) (i : Fin m) :
    posOf lyr (k + 1) i = posOf lyr k i + if lyr k = i then 1 else 0 := by
  unfold posOf
  rw [Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma posOf_zero {m : ℕ} (lyr : ℕ → Fin m) (i : Fin m) : posOf lyr 0 i = 0 := by
  simp [posOf]

lemma posOf_mono {m : ℕ} (lyr : ℕ → Fin m) (i : Fin m) {k k' : ℕ} (h : k ≤ k') :
    posOf lyr k i ≤ posOf lyr k' i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [posOf_succ]; omega

lemma exists_prev {m : ℕ} (lyr : ℕ → Fin m) (i : Fin m) (p : ℕ) :
    ∀ k, posOf lyr k i = p + 1 → ∃ j < k, lyr j = i ∧ posOf lyr j i = p := by
  intro k
  induction k with
  | zero => intro h; simp [posOf_zero] at h
  | succ k ih =>
    intro h
    rw [posOf_succ] at h
    by_cases hl : lyr k = i
    · rw [_root_.if_pos hl] at h
      exact ⟨k, Nat.lt_succ_self k, hl, by omega⟩
    · rw [_root_.if_neg hl] at h
      obtain ⟨j, hj, h1, h2⟩ := ih (by omega)
      exact ⟨j, by omega, h1, h2⟩

lemma exists_next {m : ℕ} (lyr : ℕ → Fin m) (i : Fin m) (k p : ℕ) :
    ∀ S, k ≤ S → posOf lyr k i ≤ p → p < posOf lyr S i →
      ∃ j, k ≤ j ∧ j < S ∧ lyr j = i ∧ posOf lyr j i = p := by
  intro S
  induction S with
  | zero =>
    intro hk h1 h2
    have : k = 0 := by omega
    subst this
    simp [posOf_zero] at h2
  | succ S ih =>
    intro hk h1 h2
    rw [posOf_succ] at h2
    by_cases hl : lyr S = i
    · rw [_root_.if_pos hl] at h2
      by_cases hp : p < posOf lyr S i
      · by_cases hkS : k ≤ S
        · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih hkS h1 hp
          exact ⟨j, hj1, by omega, hj3, hj4⟩
        · have : k = S + 1 := by omega
          subst this
          rw [posOf_succ, _root_.if_pos hl] at h1
          omega
      · have hpe : p = posOf lyr S i := by omega
        have hkS : k ≤ S := by
          by_contra hh
          have : k = S + 1 := by omega
          subst this
          rw [posOf_succ, _root_.if_pos hl] at h1
          omega
        exact ⟨S, hkS, Nat.lt_succ_self S, hl, hpe.symm⟩
    · rw [_root_.if_neg hl] at h2
      have hkS : k ≤ S := by
        by_contra hh
        have : k = S + 1 := by omega
        subst this
        rw [posOf_succ, _root_.if_neg hl] at h1
        omega
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih hkS h1 (by omega)
      exact ⟨j, hj1, by omega, hj3, hj4⟩

lemma slope_pos {O : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull O n H) {j : ℕ}
    (hj : j < n) : 0 < slope H j := by
  unfold slope
  have h1 := h.cost_lt j hj
  have h2 := h.dist_lt j hj
  have : (0 : ℝ) < ((H (j + 1)).1 : ℝ) - (H j).1 := by
    have : ((H j).1 : ℝ) < (H (j + 1)).1 := by exact_mod_cast h1
    linarith
  exact div_pos (by linarith) this

variable {m : ℕ} {O : Fin m → Finset (ℕ × ℝ)} {n : Fin m → ℕ} {H : Fin m → ℕ → ℕ × ℝ}
  {S : ℕ} {lyr : ℕ → Fin m}

lemma IsChain.anti' (hc : IsChain n H S lyr) {k k' : ℕ} (h : k ≤ k') (hk' : k' < S) :
    stepSl H lyr k' ≤ stepSl H lyr k := by
  induction h with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i b
    exact (hc.anti b hk').trans (ih (by omega))

lemma IsChain.pos_le (hc : IsChain n H S lyr) {k : ℕ} (hk : k ≤ S) (i : Fin m) :
    posOf lyr k i ≤ n i := by
  rw [← hc.full i]; exact posOf_mono lyr i hk

lemma stateSel_mem (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) : stateSel H lyr k ∈ sel O := by
  rw [sel, Fintype.mem_piFinset]
  intro i
  exact (hH i).mem _ (hc.pos_le hk i)

/-! ## Lemma L -/

/-- Layer-wise form of Lemma L: in every layer the vertex of `x^k` minimises `d + lam c`. -/
lemma layer_le (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) {lam : ℝ} (h0 : 0 ≤ lam) (hlo : k < S → stepSl H lyr k ≤ lam)
    (hhi : 0 < k → lam ≤ stepSl H lyr (k - 1)) (i : Fin m) :
    ∀ q ∈ O i, (stateSel H lyr k i).2 + lam * ((stateSel H lyr k i).1 : ℝ)
      ≤ q.2 + lam * (q.1 : ℝ) := by
  intro q hq
  apply (hH i).env (posOf lyr k i) (hc.pos_le hk i) lam h0
  · intro hp
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ :=
      exists_next lyr i k (posOf lyr k i) S hk le_rfl (by rw [hc.full i]; exact hp)
    have : stepSl H lyr j = slope (H i) (posOf lyr k i) := by
      unfold stepSl; rw [hj3, hj4]
    rw [← this]
    exact (hc.anti' hj1 hj2).trans (hlo (by omega))
  · intro hp
    obtain ⟨j, hj1, hj2, hj3⟩ := exists_prev lyr i (posOf lyr k i - 1) k (by omega)
    have : stepSl H lyr j = slope (H i) (posOf lyr k i - 1) := by
      unfold stepSl; rw [hj2, hj3]
    rw [← this]
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp [posOf_zero] at hp
      · exact h
    exact (hhi hk0).trans (hc.anti' (by omega) (by omega))
  · exact hq

/-- **Lemma L (Lagrangian minimisers).** For `lam` in `[lam_{k+1}, lam_k]` (with
`lam_0 = +∞`, `lam_{S+1} = 0`; `lam ≥ 0`), the greedy state `x^k` minimises `D + lam * C` over
all selections of the instance (arbitrary distortions, not only convex layers). -/
theorem lemma_L (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) {lam : ℝ} (h0 : 0 ≤ lam) (hlo : k < S → stepSl H lyr k ≤ lam)
    (hhi : 0 < k → lam ≤ stepSl H lyr (k - 1)) :
    ∀ x ∈ sel O, stD H lyr k + lam * (stC H lyr k : ℝ) ≤ dist x + lam * (cost x : ℝ) := by
  intro x hx
  rw [sel, Fintype.mem_piFinset] at hx
  have hlay := fun i => layer_le hH hc hk h0 hlo hhi i (x i) (hx i)
  unfold stD stC dist cost
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hlay i

/-! ## OPT, T1 (Everett sufficiency) -/

lemma le_OPT_iff {B : ℕ} {a : WithTop ℝ} :
    a ≤ OPT O B ↔ ∀ y ∈ sel O, cost y ≤ B → a ≤ ((dist y : ℝ) : WithTop ℝ) := by
  unfold OPT
  rw [Finset.le_inf_iff]
  simp only [Finset.mem_filter, and_imp]

lemma OPT_le {B : ℕ} {y : Sel m} (hy : y ∈ sel O) (h : cost y ≤ B) :
    OPT O B ≤ ((dist y : ℝ) : WithTop ℝ) :=
  Finset.inf_le (Finset.mem_filter.2 ⟨hy, h⟩)

/-- **T1 (Everett sufficiency; known).** If `x` minimises `D + lam * C` over all selections for
some `lam ≥ 0`, then `D(x) = OPT(C(x))`. -/
theorem everett_sufficiency {x : Sel m} (hx : x ∈ sel O) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : ∀ y ∈ sel O, dist x + lam * (cost x : ℝ) ≤ dist y + lam * (cost y : ℝ)) :
    OPT O (cost x) = ((dist x : ℝ) : WithTop ℝ) := by
  refine le_antisymm (OPT_le hx le_rfl) (le_OPT_iff.2 fun y hy hc => ?_)
  rw [WithTop.coe_le_coe]
  have h1 := hmin y hy
  have h2 : (cost y : ℝ) ≤ cost x := by exact_mod_cast hc
  nlinarith

/-! ## Step structure of the greedy -/

lemma sum_update_add {α M : Type*} [AddCommMonoid M] [DecidableEq α] [Fintype α]
    (φ : ℕ × ℝ → M) (x : α → ℕ × ℝ) (i : α) (v : ℕ × ℝ) :
    ∑ j, φ (Function.update x i v j) + φ (x i) = ∑ j, φ (x j) + φ v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => φ (x j))
    (Finset.mem_univ i)]
  have : ∑ j ∈ univ.erase i, φ (Function.update x i v j) = ∑ j ∈ univ.erase i, φ (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self]
  abel

lemma stateSel_succ (k : ℕ) :
    stateSel H lyr (k + 1) =
      Function.update (stateSel H lyr k) (lyr k) (H (lyr k) (posOf lyr k (lyr k) + 1)) := by
  funext j
  unfold stateSel
  rw [posOf_succ]
  by_cases h : lyr k = j
  · subst h; simp
  · simp [h, Function.update_of_ne (Ne.symm h)]

lemma stC_succ (k : ℕ) :
    stC H lyr (k + 1) + (H (lyr k) (posOf lyr k (lyr k))).1 =
      stC H lyr k + (H (lyr k) (posOf lyr k (lyr k) + 1)).1 := by
  unfold stC cost
  rw [stateSel_succ k]
  have := sum_update_add (fun q : ℕ × ℝ => q.1) (stateSel H lyr k) (lyr k)
    (H (lyr k) (posOf lyr k (lyr k) + 1))
  simpa [stateSel] using this

lemma stD_succ (k : ℕ) :
    stD H lyr (k + 1) + (H (lyr k) (posOf lyr k (lyr k))).2 =
      stD H lyr k + (H (lyr k) (posOf lyr k (lyr k) + 1)).2 := by
  unfold stD dist
  rw [stateSel_succ k]
  have := sum_update_add (fun q : ℕ × ℝ => q.2) (stateSel H lyr k) (lyr k)
    (H (lyr k) (posOf lyr k (lyr k) + 1))
  simpa [stateSel] using this

lemma stC_lt_succ (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k < S) : stC H lyr k < stC H lyr (k + 1) := by
  have h := stC_succ (H := H) (lyr := lyr) k
  have := (hH (lyr k)).cost_lt _ (hc.room k hk)
  omega

lemma stC_mono (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k k' : ℕ}
    (h : k ≤ k') (hk' : k' ≤ S) : stC H lyr k ≤ stC H lyr k' := by
  induction h with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i b
    exact (ih (by omega)).trans (stC_lt_succ hH hc (by omega)).le

/-- The step relation `D_k - D_{k+1} = lam_{k+1} (C_{k+1} - C_k)` with `C_k < C_{k+1}`. -/
lemma step_relation (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k < S) :
    stC H lyr k < stC H lyr (k + 1) ∧
      stD H lyr k - stD H lyr (k + 1) =
        stepSl H lyr k * ((stC H lyr (k + 1) : ℝ) - stC H lyr k) := by
  refine ⟨stC_lt_succ hH hc hk, ?_⟩
  have hC := stC_succ (H := H) (lyr := lyr) k
  have hD := stD_succ (H := H) (lyr := lyr) k
  have hlt := (hH (lyr k)).cost_lt _ (hc.room k hk)
  have hC' : ((stC H lyr (k + 1) : ℕ) : ℝ) - stC H lyr k =
      ((H (lyr k) (posOf lyr k (lyr k) + 1)).1 : ℝ) - (H (lyr k) (posOf lyr k (lyr k))).1 := by
    have : ((stC H lyr (k + 1) + (H (lyr k) (posOf lyr k (lyr k))).1 : ℕ) : ℝ) =
        ((stC H lyr k + (H (lyr k) (posOf lyr k (lyr k) + 1)).1 : ℕ) : ℝ) := by rw [hC]
    push_cast at this
    linarith
  rw [hC']
  have hne : ((H (lyr k) (posOf lyr k (lyr k) + 1)).1 : ℝ) - (H (lyr k) (posOf lyr k (lyr k))).1
      ≠ 0 := by
    have : ((H (lyr k) (posOf lyr k (lyr k))).1 : ℝ) < (H (lyr k) (posOf lyr k (lyr k) + 1)).1 := by
      exact_mod_cast hlt
    linarith
  unfold stepSl slope
  rw [div_mul_cancel₀ _ hne]
  linarith

lemma stepSl_pos (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k < S) : 0 < stepSl H lyr k :=
  slope_pos (hH (lyr k)) (hc.room k hk)

lemma lamNext_nonneg (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) (k : ℕ) :
    0 ≤ lamNext H lyr S k := by
  unfold lamNext
  split_ifs with h
  · exact (stepSl_pos hH hc h).le
  · exact le_rfl

lemma lamNext_conditions (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) :
    0 ≤ lamNext H lyr S k ∧ (k < S → stepSl H lyr k ≤ lamNext H lyr S k) ∧
      (0 < k → lamNext H lyr S k ≤ stepSl H lyr (k - 1)) := by
  refine ⟨lamNext_nonneg hH hc k, fun h => ?_, fun h => ?_⟩
  · simp [lamNext, h]
  · unfold lamNext
    split_ifs with h'
    · exact hc.anti' (by omega) h'
    · exact (stepSl_pos hH hc (by omega)).le

/-- At `lam = lam_{k+1}` the greedy state `x^k` minimises the Lagrangian (Lemma L at the
canonical multiplier). -/
lemma lemma_L_next (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) :
    ∀ x ∈ sel O, stD H lyr k + lamNext H lyr S k * (stC H lyr k : ℝ) ≤
      dist x + lamNext H lyr S k * (cost x : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := lamNext_conditions hH hc hk
  exact lemma_L hH hc hk h0 h1 h2

/-! ## T2 (breakpoint exactness) -/

/-- **T2 (breakpoint exactness).** For arbitrary costs and distortions (convex or not): if
`B = C_k` for a greedy state `k`, then `OPT(B) = D_k`. -/
theorem breakpoint_exact (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) : OPT O (stC H lyr k) = ((stD H lyr k : ℝ) : WithTop ℝ) :=
  everett_sufficiency (stateSel_mem hH hc hk) (lamNext_nonneg hH hc k) (lemma_L_next hH hc hk)

lemma minCost_le {s : Finset (ℕ × ℝ)} {p : ℕ × ℝ} (hp : p ∈ s) : minCost s ≤ p.1 :=
  Nat.sInf_le ⟨p, hp, rfl⟩

lemma cost_ge_C0 {x : Sel m} (hx : x ∈ sel O) : C0 O ≤ cost x := by
  rw [sel, Fintype.mem_piFinset] at hx
  exact Finset.sum_le_sum fun i _ => minCost_le (hx i)

/-- Largest cost among pruned options of a layer. -/
noncomputable def prunedMaxCost (s : Finset (ℕ × ℝ)) : ℕ := by
  classical exact (s.filter (IsPruned s)).sup Prod.fst

lemma hull_last_pruned {s : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull s n H) :
    IsPruned s (H n) ∧ ∀ q, IsPruned s q → q.1 ≤ (H n).1 := by
  have hmin : ∀ q ∈ s, (H n).2 ≤ q.2 := by
    intro q hq
    have := h.env n le_rfl 0 le_rfl (fun hn => by omega)
      (fun hp => (slope_pos h (by omega : n - 1 < n)).le) q hq
    simpa using this
  refine ⟨⟨h.mem n le_rfl, fun q' hq' hle => ?_⟩, fun q hq => ?_⟩
  · have hd : q'.2 = (H n).2 := le_antisymm hle.2 (hmin q' hq')
    have hc : (H n).1 ≤ q'.1 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have := h.env 0 le_rfl 1 zero_le_one (fun hn => by omega) (fun hp => by omega) q' hq'
        rw [hd] at this
        have : ((H 0).1 : ℝ) ≤ q'.1 := by linarith
        exact_mod_cast this
      · have hs := slope_pos h (by omega : n - 1 < n)
        have := h.env n le_rfl (slope H (n - 1)) hs.le (fun hn' => by omega) (fun _ => le_rfl)
          q' hq'
        rw [hd] at this
        have hc' : ((H n).1 : ℝ) ≤ q'.1 := by nlinarith
        exact_mod_cast hc'
    exact Prod.ext (le_antisymm hle.1 hc) hd
  · by_contra hgt
    push Not at hgt
    have := hq.2 (H n) (h.mem n le_rfl) ⟨hgt.le, hmin q hq.1⟩
    rw [this] at hgt
    exact lt_irrefl _ hgt

lemma prunedMaxCost_eq {s : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull s n H) :
    prunedMaxCost s = (H n).1 := by
  classical
  obtain ⟨h1, h2⟩ := hull_last_pruned h
  unfold prunedMaxCost
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    exact h2 q (Finset.mem_filter.1 hq).2
  · exact Finset.le_sup (f := Prod.fst) (Finset.mem_filter.2 ⟨h1.1, h1⟩)

lemma stC_last (hc : IsChain n H S lyr) : stC H lyr S = ∑ i, (H i (n i)).1 := by
  unfold stC cost stateSel
  simp [hc.full]

lemma stD_last (hc : IsChain n H S lyr) : stD H lyr S = ∑ i, (H i (n i)).2 := by
  unfold stD dist stateSel
  simp [hc.full]

/-- **T2, last state.** If `B` is at least the sum of the largest pruned costs, the last greedy
state (every layer at its last hull vertex, which is its last pruned option) is optimal. -/
theorem last_state_optimal (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {B : ℕ}
    (hB : ∑ i, prunedMaxCost (O i) ≤ B) : OPT O B = ((stD H lyr S : ℝ) : WithTop ℝ) := by
  have hCS : stC H lyr S ≤ B := by
    rw [stC_last hc]
    calc ∑ i, (H i (n i)).1 = ∑ i, prunedMaxCost (O i) :=
          Finset.sum_congr rfl fun i _ => (prunedMaxCost_eq (hH i)).symm
      _ ≤ B := hB
  refine le_antisymm (OPT_le (stateSel_mem hH hc le_rfl) hCS) (le_OPT_iff.2 fun y hy _ => ?_)
  rw [WithTop.coe_le_coe]
  have := lemma_L hH hc (k := S) le_rfl (le_refl 0) (fun h => by omega)
    (fun h => by
      have : 0 ≤ stepSl H lyr (S - 1) := (stepSl_pos hH hc (by omega)).le
      simpa using this) y hy
  simpa using this

/-- Port of `gcd_budget_reduction` from the Arah repository (`Arah/BitAllocation.lean`,
read-only source): when every selection costs `c0 + k * g`, budgets `B` and
`c0 + g * ((B - c0) / g)` have the same feasible set. -/
theorem gcd_budget_reduction (c0 g B k : ℕ) (hg : 0 < g) (hB : c0 ≤ B) :
    c0 + k * g ≤ B ↔ c0 + k * g ≤ c0 + g * ((B - c0) / g) := by
  have hdiv : k * g ≤ B - c0 ↔ k ≤ (B - c0) / g := by
    rw [Nat.le_div_iff_mul_le hg]
  constructor
  · intro h
    have hk : k ≤ (B - c0) / g := hdiv.mp (by omega)
    have hmul : k * g ≤ g * ((B - c0) / g) := by
      calc k * g ≤ ((B - c0) / g) * g := Nat.mul_le_mul_right g hk
        _ = g * ((B - c0) / g) := Nat.mul_comm _ _
    omega
  · intro h
    have hrem : g * ((B - c0) / g) ≤ B - c0 := Nat.mul_div_le (B - c0) g
    omega

/-- **T2, gcd refinement.** If `g > 0` divides every `c_ij - c_i0` (for instance the gcd of
these differences when it is positive) then, for `B ≥ C0`, `OPT(B) = OPT(B^)` with
`B^ = C0 + g * ⌊(B - C0)/g⌋`. -/
theorem OPT_gcd_reduce {g B : ℕ} (hg : 0 < g)
    (hdiv : ∀ i, ∀ p ∈ O i, g ∣ p.1 - minCost (O i)) (hB : C0 O ≤ B) :
    OPT O B = OPT O (C0 O + g * ((B - C0 O) / g)) := by
  have key : ∀ y ∈ sel O, cost y ≤ B ↔ cost y ≤ C0 O + g * ((B - C0 O) / g) := by
    intro y hy
    have hy' := hy
    rw [sel, Fintype.mem_piFinset] at hy'
    have hge := cost_ge_C0 hy
    have hd : g ∣ cost y - C0 O := by
      have : cost y - C0 O = ∑ i, ((y i).1 - minCost (O i)) := by
        have h1 : ∀ i, minCost (O i) ≤ (y i).1 := fun i => minCost_le (hy' i)
        have h2 : cost y = ∑ i, ((y i).1 - minCost (O i)) + C0 O := by
          unfold cost C0
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (h1 i)).symm
        omega
      rw [this]
      exact Finset.dvd_sum fun i _ => hdiv i _ (hy' i)
    obtain ⟨k, hk⟩ := hd
    have hcy : cost y = C0 O + k * g := by
      rw [mul_comm] at hk; omega
    rw [hcy]
    exact gcd_budget_reduction (C0 O) g B k hg hB
  unfold OPT
  have : (sel O).filter (fun x => cost x ≤ B) =
      (sel O).filter (fun x => cost x ≤ C0 O + g * ((B - C0 O) / g)) :=
    Finset.filter_congr key
  rw [this]

/-- **T2, gcd refinement for breakpoints**: if `B^ = C_k` then `OPT(B) = D_k`. -/
theorem breakpoint_exact_gcd (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr)
    {g B k : ℕ} (hk : k ≤ S) (hg : 0 < g)
    (hdiv : ∀ i, ∀ p ∈ O i, g ∣ p.1 - minCost (O i)) (hB : C0 O ≤ B)
    (hbp : C0 O + g * ((B - C0 O) / g) = stC H lyr k) :
    OPT O B = ((stD H lyr k : ℝ) : WithTop ℝ) := by
  rw [OPT_gcd_reduce hg hdiv hB, hbp]
  exact breakpoint_exact hH hc hk

/-! ## T3 (dual bound and gap certificate) -/

/-- The dual bound `L(B) = D_k - (B - C_k) * lam_{k+1}` (with `lam_{S+1} = 0`, so `L(B) = D_S`
past the last state). -/
noncomputable def dualL (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (S k B : ℕ) : ℝ :=
  stD H lyr k - ((B : ℝ) - stC H lyr k) * lamNext H lyr S k

/-- Weak duality (reusing `Formal.Stats.LagrangeDual.weak_duality`): `L(B) ≤ D(y)` for every
feasible selection `y`, for arbitrary distortions. -/
theorem dual_bound_valid (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) (B : ℕ) : ∀ y ∈ sel O, cost y ≤ B → dualL H lyr S k B ≤ dist y := by
  intro y hy hyB
  let X := {z // z ∈ sel O}
  let f : X → ℝ := fun z => dist z.1
  let g : Unit → X → ℝ := fun _ z => (cost z.1 : ℝ) - B
  let lam : Unit → ℝ := fun _ => lamNext H lyr S k
  let x0 : X := ⟨stateSel H lyr k, stateSel_mem hH hc hk⟩
  have : Nonempty X := ⟨x0⟩
  have hbdd : BddBelow (Set.range (Formal.Stats.LagrangeDual.lagrangian f g lam)) :=
    (Set.finite_range _).bddBelow
  have hL : ∀ z : X, Formal.Stats.LagrangeDual.lagrangian f g lam z =
      dist z.1 + lamNext H lyr S k * ((cost z.1 : ℝ) - B) := by
    intro z
    simp [Formal.Stats.LagrangeDual.lagrangian, f, g, lam]
  have hdual : Formal.Stats.LagrangeDual.dualFn f g lam =
      Formal.Stats.LagrangeDual.lagrangian f g lam x0 := by
    unfold Formal.Stats.LagrangeDual.dualFn
    refine le_antisymm (ciInf_le hbdd x0) (le_ciInf fun z => ?_)
    rw [hL, hL]
    have := lemma_L_next hH hc hk z.1 z.2
    show stD H lyr k + lamNext H lyr S k * ((stC H lyr k : ℝ) - B) ≤ _
    nlinarith
  have hweak := Formal.Stats.LagrangeDual.weak_duality f g lam ⟨y, hy⟩ hbdd
    (fun _ => by simp only [g]; have : (cost y : ℝ) ≤ B := by exact_mod_cast hyB
                 linarith) (fun _ => lamNext_nonneg hH hc k)
  rw [hdual, hL] at hweak
  unfold dualL
  have : stD H lyr k + lamNext H lyr S k * ((stC H lyr k : ℝ) - B) ≤ dist y := hweak
  nlinarith

/-! ### Greedy-skip -/

/-- State of greedy-skip: current cost, closed layers, positions. -/
structure SkipSt (m : ℕ) where
  c : ℕ
  blk : Finset (Fin m)
  pos : Fin m → ℕ

/-- Greedy-skip run: apply the hull edges in greedy order; an edge that does not fit closes its
layer, and later edges of a closed layer are skipped. -/
noncomputable def skipRun (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (B : ℕ) : ℕ → SkipSt m
  | 0 => ⟨∑ i, (H i 0).1, ∅, fun _ => 0⟩
  | j + 1 =>
    if lyr j ∈ (skipRun H lyr B j).blk then skipRun H lyr B j
    else if (skipRun H lyr B j).c + ((H (lyr j) ((skipRun H lyr B j).pos (lyr j) + 1)).1
        - (H (lyr j) ((skipRun H lyr B j).pos (lyr j))).1) ≤ B then
      ⟨(skipRun H lyr B j).c + ((H (lyr j) ((skipRun H lyr B j).pos (lyr j) + 1)).1
        - (H (lyr j) ((skipRun H lyr B j).pos (lyr j))).1), (skipRun H lyr B j).blk,
        Function.update (skipRun H lyr B j).pos (lyr j) ((skipRun H lyr B j).pos (lyr j) + 1)⟩
    else ⟨(skipRun H lyr B j).c, insert (lyr j) (skipRun H lyr B j).blk,
      (skipRun H lyr B j).pos⟩

/-- Distortion of the greedy-skip selection. -/
noncomputable def skipValue (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (S B : ℕ) : ℝ :=
  ∑ i, (H i ((skipRun H lyr B S).pos i)).2

lemma skip_inv (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {B : ℕ}
    (hB0 : stC H lyr 0 ≤ B) : ∀ j, j ≤ S →
    (skipRun H lyr B j).c = ∑ i, (H i ((skipRun H lyr B j).pos i)).1 ∧
    (skipRun H lyr B j).c ≤ B ∧
    ∀ i, (skipRun H lyr B j).pos i ≤ posOf lyr j i ∧
      (i ∉ (skipRun H lyr B j).blk → (skipRun H lyr B j).pos i = posOf lyr j i) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨?_, ?_, fun i => ?_⟩
    · simp [skipRun]
    · have : stC H lyr 0 = ∑ i, (H i 0).1 := by simp [stC, cost, stateSel, posOf_zero]
      simp only [skipRun]; omega
    · simp [skipRun, posOf_zero]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hps := posOf_succ lyr j
    rw [skipRun]
    by_cases hb : lyr j ∈ (skipRun H lyr B j).blk
    · rw [_root_.if_pos hb]
      refine ⟨h1, h2, fun i => ⟨?_, fun hi => ?_⟩⟩
      · have := (h3 i).1; rw [hps i]; omega
      · have hne : lyr j ≠ i := fun h => hi (h ▸ hb)
        rw [hps i, _root_.if_neg hne]; exact (h3 i).2 hi
    · rw [_root_.if_neg hb]
      have hp : (skipRun H lyr B j).pos (lyr j) = posOf lyr j (lyr j) := (h3 _).2 hb
      have hlt := (hH (lyr j)).cost_lt _ (hc.room j (by omega))
      by_cases hf : (skipRun H lyr B j).c + ((H (lyr j) ((skipRun H lyr B j).pos (lyr j) + 1)).1
          - (H (lyr j) ((skipRun H lyr B j).pos (lyr j))).1) ≤ B
      · rw [_root_.if_pos hf]
        refine ⟨?_, hf, fun i => ?_⟩
        · show _ = ∑ i, (H i (Function.update (skipRun H lyr B j).pos (lyr j)
              ((skipRun H lyr B j).pos (lyr j) + 1) i)).1
          have hsel' : ∀ i, H i (Function.update (skipRun H lyr B j).pos (lyr j)
              ((skipRun H lyr B j).pos (lyr j) + 1) i) =
              Function.update (fun i => H i ((skipRun H lyr B j).pos i)) (lyr j)
                (H (lyr j) ((skipRun H lyr B j).pos (lyr j) + 1)) i := by
            intro i
            by_cases h : i = lyr j
            · subst h; simp
            · simp [Function.update_of_ne h]
          simp only [hsel']
          have h := sum_update_add (fun q : ℕ × ℝ => q.1)
            (fun i => H i ((skipRun H lyr B j).pos i)) (lyr j)
            (H (lyr j) ((skipRun H lyr B j).pos (lyr j) + 1))
          rw [← hp] at hlt
          omega
        · by_cases hi : i = lyr j
          · subst hi
            simp only [Function.update_self]
            rw [hps, _root_.if_pos rfl]
            exact ⟨by omega, fun _ => by omega⟩
          · simp only [Function.update_of_ne hi]
            rw [hps i, _root_.if_neg (Ne.symm hi)]
            exact h3 i
      · rw [_root_.if_neg hf]
        refine ⟨h1, h2, fun i => ?_⟩
        by_cases hi : i = lyr j
        · subst hi
          rw [hps, _root_.if_pos rfl]
          exact ⟨by have := (h3 (lyr j)).1; simp only; omega,
            fun h => absurd (Finset.mem_insert_self _ _) h⟩
        · rw [hps i, _root_.if_neg (Ne.symm hi)]
          exact ⟨(h3 i).1, fun h => (h3 i).2 (fun h' => h (Finset.mem_insert_of_mem h'))⟩

lemma skip_feasible (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {B : ℕ}
    (hB0 : stC H lyr 0 ≤ B) :
    OPT O B ≤ ((skipValue H lyr S B : ℝ) : WithTop ℝ) := by
  obtain ⟨h1, h2, h3⟩ := skip_inv hH hc hB0 S le_rfl
  have hmem : (fun i => H i ((skipRun H lyr B S).pos i)) ∈ sel O := by
    rw [sel, Fintype.mem_piFinset]
    intro i
    exact (hH i).mem _ (le_trans (h3 i).1 (hc.full i).le)
  have := OPT_le (B := B) hmem (by simpa [cost] using (h1 ▸ h2))
  simpa [skipValue, dist] using this

/-- **T3 (dual bound and gap certificate).** Let `C_k ≤ B < C_{k+1}` (or `k = S`, i.e. `B ≥ C_S`),
`L(B) = D_k - (B - C_k) * lam_{k+1}` (`= D_S` when `k = S`) and `U(B) = min (greedy-skip, D_k)`.
Then
1. `L(B) ≤ OPT(B)` for arbitrary distortions;
2. `D_k` is the value of a feasible selection, `OPT(B) ≤ D_k`, and
   `D_k - L(B) = (B - C_k) * lam_{k+1}` (`≥ 0`), which is `< D_k - D_{k+1}` when `k < S`;
3. `OPT(B) ≤ U(B) ≤ D_k`, so the certified gap `U(B) - L(B)` is at least `U(B) - OPT(B)`. -/
theorem gap_certificate (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k B : ℕ}
    (hk : k ≤ S) (hCk : stC H lyr k ≤ B) (hnext : k < S → B < stC H lyr (k + 1)) :
    ((dualL H lyr S k B : ℝ) : WithTop ℝ) ≤ OPT O B ∧
    OPT O B ≤ ((stD H lyr k : ℝ) : WithTop ℝ) ∧
    stD H lyr k - dualL H lyr S k B = ((B : ℝ) - stC H lyr k) * lamNext H lyr S k ∧
    0 ≤ ((B : ℝ) - stC H lyr k) * lamNext H lyr S k ∧
    (k < S → ((B : ℝ) - stC H lyr k) * lamNext H lyr S k < stD H lyr k - stD H lyr (k + 1)) ∧
    OPT O B ≤ ((min (skipValue H lyr S B) (stD H lyr k) : ℝ) : WithTop ℝ) ∧
    min (skipValue H lyr S B) (stD H lyr k) ≤ stD H lyr k := by
  have hB0 : stC H lyr 0 ≤ B := (stC_mono hH hc (Nat.zero_le k) hk).trans hCk
  have hCkR : (stC H lyr k : ℝ) ≤ B := by exact_mod_cast hCk
  have hlam := lamNext_nonneg hH hc k
  refine ⟨le_OPT_iff.2 fun y hy hyB => ?_, OPT_le (stateSel_mem hH hc hk) hCk, ?_, ?_, ?_, ?_,
    min_le_right _ _⟩
  · rw [WithTop.coe_le_coe]; exact dual_bound_valid hH hc hk B y hy hyB
  · unfold dualL; ring
  · exact mul_nonneg (by linarith) hlam
  · intro hks
    obtain ⟨hlt, hrel⟩ := step_relation hH hc hks
    have hnx := hnext hks
    have hnxR : (B : ℝ) < stC H lyr (k + 1) := by exact_mod_cast hnx
    have hpos := stepSl_pos hH hc hks
    have : lamNext H lyr S k = stepSl H lyr k := by simp [lamNext, hks]
    rw [this, hrel]
    nlinarith
  · have h1 := skip_feasible hH hc hB0
    have h2 : OPT O B ≤ ((stD H lyr k : ℝ) : WithTop ℝ) := OPT_le (stateSel_mem hH hc hk) hCk
    rcases le_total (skipValue H lyr S B) (stD H lyr k) with h | h
    · rw [min_eq_left h]; exact h1
    · rw [min_eq_right h]; exact h2

lemma cost_form {g : ℕ} (hdiv : ∀ i, ∀ p ∈ O i, g ∣ p.1 - minCost (O i)) {y : Sel m}
    (hy : y ∈ sel O) : ∃ a, cost y = C0 O + g * a := by
  have hy' := hy
  rw [sel, Fintype.mem_piFinset] at hy'
  have h1 : ∀ i, minCost (O i) ≤ (y i).1 := fun i => minCost_le (hy' i)
  have h2 : cost y = ∑ i, ((y i).1 - minCost (O i)) + C0 O := by
    unfold cost C0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (h1 i)).symm
  have hd : g ∣ ∑ i, ((y i).1 - minCost (O i)) :=
    Finset.dvd_sum fun i _ => hdiv i _ (hy' i)
  obtain ⟨a, ha⟩ := hd
  exact ⟨a, by omega⟩

/-- **T3 (2), gcd refinement.** With `B^ = C0 + g ⌊(B - C0)/g⌋` in place of `B` (where `g > 0`
divides all `c_ij - c_i0`), the certificate gap factor is at most `lam_{k+1} (Δc - g)`,
`Δc = C_{k+1} - C_k`; and `OPT(B) = OPT(B^)`. -/
theorem gap_certificate_gcd (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr)
    {g B k : ℕ} (hg : 0 < g) (hdiv : ∀ i, ∀ p ∈ O i, g ∣ p.1 - minCost (O i))
    (hB : C0 O ≤ B) (hk : k < S)
    (hCk : stC H lyr k ≤ C0 O + g * ((B - C0 O) / g))
    (hnext : C0 O + g * ((B - C0 O) / g) < stC H lyr (k + 1)) :
    OPT O B = OPT O (C0 O + g * ((B - C0 O) / g)) ∧
    (((C0 O + g * ((B - C0 O) / g) : ℕ) : ℝ) - stC H lyr k) * lamNext H lyr S k ≤
      lamNext H lyr S k * (((stC H lyr (k + 1) : ℕ) : ℝ) - stC H lyr k - g) := by
  refine ⟨OPT_gcd_reduce hg hdiv hB, ?_⟩
  obtain ⟨a, ha⟩ := cost_form hdiv (stateSel_mem hH hc hk.le)
  obtain ⟨b, hb⟩ := cost_form hdiv (stateSel_mem hH hc (Nat.succ_le_of_lt hk))
  have hq : a ≤ (B - C0 O) / g ∧ (B - C0 O) / g < b := by
    have e1 : stC H lyr k = C0 O + g * a := ha
    have e2 : stC H lyr (k + 1) = C0 O + g * b := hb
    constructor
    · by_contra h
      push Not at h
      have := Nat.mul_lt_mul_of_pos_left h hg
      omega
    · by_contra h
      push Not at h
      have := Nat.mul_le_mul_left g h
      omega
  have e1 : stC H lyr k = C0 O + g * a := ha
  have e2 : stC H lyr (k + 1) = C0 O + g * b := hb
  have hlam := lamNext_nonneg hH hc k
  have hle : ((C0 O + g * ((B - C0 O) / g) : ℕ) : ℝ) - stC H lyr k ≤
      ((stC H lyr (k + 1) : ℕ) : ℝ) - stC H lyr k - g := by
    have : C0 O + g * ((B - C0 O) / g) + g ≤ stC H lyr (k + 1) := by
      have := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hq.2)
      rw [e2]; nlinarith
    have : ((C0 O + g * ((B - C0 O) / g) + g : ℕ) : ℝ) ≤ stC H lyr (k + 1) := by
      exact_mod_cast this
    push_cast at this ⊢
    linarith
  nlinarith


/-! ## T4 (uniform lattice) -/

lemma exists_pruned_le {s : Finset (ℕ × ℝ)} {q : ℕ × ℝ} (hq : q ∈ s) :
    ∃ q', IsPruned s q' ∧ q' ≤ q := by
  classical
  obtain ⟨mm, hm⟩ := Finset.exists_minimal (s := s.filter fun x => x ≤ q)
    ⟨q, Finset.mem_filter.2 ⟨hq, le_rfl⟩⟩
  have hm1 := Finset.mem_filter.1 hm.prop
  refine ⟨mm, ⟨hm1.1, fun q' hq' hle => ?_⟩, hm1.2⟩
  have : q' ∈ s.filter fun x => x ≤ q := Finset.mem_filter.2 ⟨hq', hle.trans hm1.2⟩
  exact le_antisymm hle (hm.2 this hle)

lemma hull_first_min {s : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull s n H) :
    ∀ q ∈ s, (H 0).1 ≤ q.1 := by
  intro q hq
  by_contra hlt
  push Not at hlt
  have hlt' : (q.1 : ℝ) + 1 ≤ (H 0).1 := by exact_mod_cast hlt
  set lam : ℝ := |slope H 0| + |q.2 - (H 0).2| + 1 with hlam
  have h0 : 0 ≤ lam := by positivity
  have := h.env 0 (Nat.zero_le n) lam h0 (fun _ => by
    have := le_abs_self (slope H 0)
    have := abs_nonneg (q.2 - (H 0).2)
    linarith) (fun hp => by omega) q hq
  have habs := le_abs_self (q.2 - (H 0).2)
  nlinarith [abs_nonneg (q.2 - (H 0).2), abs_nonneg (slope H 0)]

lemma hull_minCost {s : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull s n H) :
    minCost s = (H 0).1 := by
  apply le_antisymm
  · exact minCost_le (h.mem 0 (Nat.zero_le n))
  · have hne : (Prod.fst '' (s : Set (ℕ × ℝ))).Nonempty := ⟨_, H 0, h.mem 0 (Nat.zero_le n), rfl⟩
    obtain ⟨p, hp, hpe⟩ := Nat.sInf_mem hne
    unfold minCost
    rw [← hpe]
    exact hull_first_min h p hp

lemma hull_cost_lattice {n : ℕ} {H : ℕ → ℕ × ℝ} {u : ℕ}
    (hstep : ∀ j < n, (H (j + 1)).1 = (H j).1 + u) : ∀ j ≤ n, (H j).1 = (H 0).1 + j * u := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [hstep j (by omega), ih (by omega)]
    ring

/-- **T4 (uniform lattice; recovers the equal-step convex case).** Suppose every layer is convex
(every pruned option is on the lower hull; the hull keeps collinear points) and every
consecutive hull cost difference in every layer equals the same `u > 0`. Then for every
`B ≥ C0` the last greedy state with cost `≤ B` is optimal: `OPT(B) = D_k` whenever
`C_k ≤ B` and (`k = S` or `B < C_{k+1}`). -/
theorem uniform_lattice_exact (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr)
    (hconv : ∀ i, LayerConvex (O i)) {u : ℕ} (hu : 0 < u)
    (hstep : ∀ i, ∀ j < n i, (H i (j + 1)).1 = (H i j).1 + u) {B k : ℕ} (_hB : C0 O ≤ B)
    (hk : k ≤ S) (hCk : stC H lyr k ≤ B) (hnext : k < S → B < stC H lyr (k + 1)) :
    OPT O B = ((stD H lyr k : ℝ) : WithTop ℝ) := by
  refine le_antisymm (OPT_le (stateSel_mem hH hc hk) hCk) (le_OPT_iff.2 fun y hy hyB => ?_)
  rw [WithTop.coe_le_coe]
  have hy' := hy
  rw [sel, Fintype.mem_piFinset] at hy'
  -- replace each option by a pruned option below it, which is a hull vertex
  have hex : ∀ i, ∃ j ≤ n i, (H i j) ≤ y i := by
    intro i
    obtain ⟨q, hq, hqle⟩ := exists_pruned_le (hy' i)
    obtain ⟨j, hj, hjq⟩ := (hH i).complete q hq (hconv i q hq)
    exact ⟨j, hj, hjq ▸ hqle⟩
  choose jj hjj hle using hex
  set y' : Sel m := fun i => H i (jj i) with hy'def
  have hy'sel : y' ∈ sel O := by
    rw [sel, Fintype.mem_piFinset]; exact fun i => (hH i).mem _ (hjj i)
  have hdist : dist y' ≤ dist y := Finset.sum_le_sum fun i _ => (hle i).2
  have hcost : cost y' ≤ cost y := Finset.sum_le_sum fun i _ => (hle i).1
  have hlat : ∀ i, ∀ j ≤ n i, (H i j).1 = minCost (O i) + j * u := fun i j hj => by
    rw [hull_minCost (hH i)]; exact hull_cost_lattice (hstep i) j hj
  have hC0 : C0 O = ∑ i, (H i 0).1 := Finset.sum_congr rfl fun i _ => hull_minCost (hH i)
  have hcy' : cost y' = C0 O + (∑ i, jj i) * u := by
    unfold cost
    simp only [hy'def]
    rw [Finset.sum_congr rfl fun i _ => hlat i (jj i) (hjj i), Finset.sum_add_distrib,
      ← Finset.sum_mul]
    rfl
  have hcs : stC H lyr k = C0 O + (∑ i, posOf lyr k i) * u := by
    unfold stC cost stateSel
    rw [Finset.sum_congr rfl fun i _ => hlat i (posOf lyr k i) (hc.pos_le hk i),
      Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have hle_k : cost y' ≤ stC H lyr k := by
    by_cases hks : k < S
    · -- `C_{k+1} = C_k + u`
      have h1 := stC_succ (H := H) (lyr := lyr) k
      have h2 := hstep (lyr k) (posOf lyr k (lyr k)) (hc.room k hks)
      have h3 := hnext hks
      have hyB' : cost y' ≤ B := hcost.trans hyB
      by_contra hcon
      push Not at hcon
      rw [hcy', hcs] at hcon
      have hlt : (∑ i, posOf lyr k i) < ∑ i, jj i := by
        by_contra hh; push Not at hh
        have := Nat.mul_le_mul_right u hh
        omega
      have h4 := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h4
      omega
    · have hkS : k = S := by omega
      subst hkS
      have : ∀ i, jj i ≤ posOf lyr k i := fun i => by rw [hc.full i]; exact hjj i
      rw [hcy', hcs]
      have := Nat.mul_le_mul_right u (Finset.sum_le_sum fun i (_ : i ∈ univ) => this i)
      omega
  have hmin := lemma_L_next hH hc hk y' hy'sel
  have hcR : (cost y' : ℝ) ≤ stC H lyr k := by exact_mod_cast hle_k
  have hlam := lamNext_nonneg hH hc k
  nlinarith


/-! ## T7 (granularity sandwich) -/

/-- Floor-scaled instance: costs `⌊c/G⌋`. -/
noncomputable def floorInst (G : ℕ) (O : Fin m → Finset (ℕ × ℝ)) : Fin m → Finset (ℕ × ℝ) :=
  fun i => (O i).image fun p => (p.1 / G, p.2)

/-- Ceiling-scaled instance: costs `⌈c/G⌉`. -/
noncomputable def ceilInst (G : ℕ) (O : Fin m → Finset (ℕ × ℝ)) : Fin m → Finset (ℕ × ℝ) :=
  fun i => (O i).image fun p => ((p.1 + G - 1) / G, p.2)

lemma sum_div_le {G : ℕ} (hG : 0 < G) (a : Fin m → ℕ) : ∑ i, a i / G ≤ (∑ i, a i) / G := by
  rw [Nat.le_div_iff_mul_le hG, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _

/-- **T7 (granularity sandwich).** For `G ≥ 1`, with `LB_G` (resp. `UB_G`) the optimum of the
instance with costs `⌊c/G⌋` (resp. `⌈c/G⌉`) and budget `⌊B/G⌋`:
`LB_G ≤ OPT(B) ≤ UB_G` (as elements of `ℝ ∪ {+∞}`; the ceiling optimum is `+∞` when its
instance is infeasible). -/
theorem granularity_sandwich {G : ℕ} (hG : 1 ≤ G) (O : Fin m → Finset (ℕ × ℝ)) (B : ℕ) :
    OPT (floorInst G O) (B / G) ≤ OPT O B ∧ OPT O B ≤ OPT (ceilInst G O) (B / G) := by
  constructor
  · refine le_OPT_iff.2 fun y hy hyB => ?_
    have hy' := hy
    rw [sel, Fintype.mem_piFinset] at hy'
    let yf : Sel m := fun i => ((y i).1 / G, (y i).2)
    have hmem : yf ∈ sel (floorInst G O) := by
      rw [sel, Fintype.mem_piFinset]
      intro i
      exact Finset.mem_image.2 ⟨y i, hy' i, rfl⟩
    have hc : cost yf ≤ B / G :=
      (sum_div_le hG (fun i => (y i).1)).trans (Nat.div_le_div_right hyB)
    have := OPT_le hmem hc
    have hd : dist yf = dist y := rfl
    rwa [hd] at this
  · refine le_OPT_iff.2 fun z hz hzB => ?_
    have hz' := hz
    rw [sel, Fintype.mem_piFinset] at hz'
    have hex : ∀ i, ∃ p ∈ O i, ((p.1 + G - 1) / G, p.2) = z i := fun i => by
      simpa [ceilInst, Finset.mem_image] using hz' i
    choose p hp hpz using hex
    have hpsel : p ∈ sel O := by rw [sel, Fintype.mem_piFinset]; exact hp
    have hdist : dist p = dist z := by
      unfold dist
      exact Finset.sum_congr rfl fun i _ => by rw [← hpz i]
    have hcost : cost p ≤ B := by
      have h1 : ∀ i, (p i).1 ≤ G * (z i).1 := fun i => by
        rw [← hpz i]
        have h2 := Nat.div_add_mod ((p i).1 + G - 1) G
        have h3 := Nat.mod_lt ((p i).1 + G - 1) (by omega : 0 < G)
        show (p i).1 ≤ G * (((p i).1 + G - 1) / G)
        omega
      have h2 : cost p ≤ G * cost z := by
        unfold cost
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => h1 i
      calc cost p ≤ G * cost z := h2
        _ ≤ G * (B / G) := Nat.mul_le_mul_left G hzB
        _ ≤ B := Nat.mul_div_le B G
    have := OPT_le hpsel hcost
    rwa [hdist] at this

/-- **T7, exact case.** If `G` divides every cost then `LB_G = UB_G = OPT(B)`. -/
theorem granularity_exact {G : ℕ} (hG : 1 ≤ G) (O : Fin m → Finset (ℕ × ℝ))
    (hdiv : ∀ i, ∀ p ∈ O i, G ∣ p.1) (B : ℕ) :
    OPT (floorInst G O) (B / G) = OPT O B ∧ OPT (ceilInst G O) (B / G) = OPT O B := by
  have hce : ceilInst G O = floorInst G O := by
    funext i
    unfold ceilInst floorInst
    apply Finset.image_congr
    intro p hp
    obtain ⟨c, hc⟩ := hdiv i p hp
    have : (p.1 + G - 1) / G = p.1 / G := by
      rw [hc]
      have : (G * c + G - 1) / G = c := by
        rw [show G * c + G - 1 = (G - 1) + G * c by omega, Nat.add_mul_div_left _ _ (by omega)]
        rw [Nat.div_eq_of_lt (by omega)]; simp
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    simp [this]
  obtain ⟨h1, h2⟩ := granularity_sandwich hG O B
  rw [hce] at h2
  exact ⟨le_antisymm h1 h2, by rw [hce]; exact le_antisymm h1 h2⟩

/-! ## T9 (certified frontier) -/

lemma OPT_anti {B B' : ℕ} (h : B ≤ B') : OPT O B' ≤ OPT O B := by
  unfold OPT
  apply Finset.inf_mono
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.trans h⟩

lemma exists_realiser {B : ℕ} {D : ℝ} (h : OPT O B = ((D : ℝ) : WithTop ℝ)) :
    ∃ y ∈ sel O, cost y ≤ B ∧ dist y = D := by
  classical
  have hne : ((sel O).filter fun x => cost x ≤ B).Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty] at hh
    unfold OPT at h
    rw [hh] at h
    simp at h
  obtain ⟨y, hy, hyy⟩ := Finset.exists_mem_eq_inf _ hne (fun x => ((dist x : ℝ) : WithTop ℝ))
  unfold OPT at h
  rw [hyy] at h
  have := Finset.mem_filter.1 hy
  exact ⟨y, this.1, this.2, WithTop.coe_injective h⟩

/-- **T9 (certified frontier).** Let `a ≤ b` be budgets with exactly known optima
`D_a = OPT(a)`, `D_b = OPT(b)` and `D_a - D_b ≤ ε`. Then there is an actual selection `y` of cost
`≤ a` with `D(y) = D_a = OPT(c)` for `c = cost y`, and every `B` with `a ≤ B ≤ b` has
`OPT(B) ≤ D_a ≤ OPT(B) + ε`; so the listed point `y` (cost `≤ B`) has distortion
`≤ OPT(B) + ε`. -/
theorem certified_frontier {a b : ℕ} {Da Db ε : ℝ} (_hab : a ≤ b)
    (ha : OPT O a = ((Da : ℝ) : WithTop ℝ)) (hb : OPT O b = ((Db : ℝ) : WithTop ℝ))
    (hε : Da - Db ≤ ε) :
    ∃ y ∈ sel O, cost y ≤ a ∧ dist y = Da ∧ OPT O (cost y) = OPT O a ∧
      ∀ B, a ≤ B → B ≤ b →
        OPT O B ≤ ((Da : ℝ) : WithTop ℝ) ∧ ((Da : ℝ) : WithTop ℝ) ≤ OPT O B + ((ε : ℝ) : WithTop ℝ) ∧
        ((dist y : ℝ) : WithTop ℝ) ≤ OPT O B + ((ε : ℝ) : WithTop ℝ) ∧ cost y ≤ B := by
  obtain ⟨y, hy, hyc, hyd⟩ := exists_realiser ha
  refine ⟨y, hy, hyc, hyd, ?_, fun B haB hBb => ?_⟩
  · apply le_antisymm
    · rw [ha, ← hyd]; exact OPT_le hy le_rfl
    · exact OPT_anti hyc
  · have h1 : OPT O B ≤ ((Da : ℝ) : WithTop ℝ) := ha ▸ OPT_anti haB
    have h2 : ((Db : ℝ) : WithTop ℝ) ≤ OPT O B := hb ▸ OPT_anti hBb
    have h3 : ((Da : ℝ) : WithTop ℝ) ≤ OPT O B + ((ε : ℝ) : WithTop ℝ) := by
      calc ((Da : ℝ) : WithTop ℝ) ≤ ((Db + ε : ℝ) : WithTop ℝ) := by
            rw [WithTop.coe_le_coe]; linarith
        _ = ((Db : ℝ) : WithTop ℝ) + ((ε : ℝ) : WithTop ℝ) := WithTop.coe_add _ _
        _ ≤ OPT O B + ((ε : ℝ) : WithTop ℝ) := add_le_add_left h2 _
    exact ⟨h1, h3, by rw [hyd]; exact h3, hyc.trans haB⟩

/-- **T9, node lists.** For budget nodes `nd 0 ≤ ... ≤ nd N` (`N ≥ 1`) with exactly known optima
`Dv k = OPT(nd k)` and `Dv k - Dv (k+1) ≤ ε` for `k < N`, every `B` with `nd 0 ≤ B ≤ nd N` lies in
some interval `[nd k, nd (k+1)]` with `OPT(B) ≤ Dv k ≤ OPT(B) + ε`; with a solve cap leaving some
intervals open, take `ε` the largest gap over the open intervals. -/
theorem certified_frontier_nodes (nd : ℕ → ℕ) (hmono : Monotone nd) (Dv : ℕ → ℝ) {N : ℕ}
    (hN : 1 ≤ N) (hopt : ∀ k ≤ N, OPT O (nd k) = ((Dv k : ℝ) : WithTop ℝ)) {ε : ℝ}
    (hgap : ∀ k < N, Dv k - Dv (k + 1) ≤ ε) {B : ℕ} (h0 : nd 0 ≤ B) (hB : B ≤ nd N) :
    ∃ k < N, nd k ≤ B ∧ B ≤ nd (k + 1) ∧ OPT O B ≤ ((Dv k : ℝ) : WithTop ℝ) ∧
      ((Dv k : ℝ) : WithTop ℝ) ≤ OPT O B + ((ε : ℝ) : WithTop ℝ) := by
  have hint : ∃ k < N, nd k ≤ B ∧ B ≤ nd (k + 1) := by
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hle : B ≤ nd N
      · rcases Nat.eq_zero_or_pos N with hN0 | hN0
        · subst hN0; exact ⟨0, by omega, h0, hle.trans (hmono (by omega))⟩
        · obtain ⟨k, hk, h1, h2⟩ := ih hN0 (fun k hk => hopt k (by omega))
            (fun k hk => hgap k (by omega)) hle
          exact ⟨k, by omega, h1, h2⟩
      · exact ⟨N, by omega, by omega, hB⟩
  obtain ⟨k, hk, h1, h2⟩ := hint
  obtain ⟨y, -, -, -, -, hh⟩ := certified_frontier (O := O) (hmono (Nat.le_succ k))
    (hopt k hk.le) (hopt (k + 1) hk) (hgap k hk)
  have := hh B h1 h2
  exact ⟨k, hk, h1, h2, this.1, this.2.1⟩


/-! ## T8 (dual bound, reduced-cost fixing, bounded DP) -/

section T8

variable (O : Fin m → Finset (ℕ × ℝ)) (P Q : ℝ)

/-- `min_j (Q d_ij + P c_ij)` over layer `i`. -/
noncomputable def minVal (i : Fin m) : ℝ :=
  sInf ((fun q : ℕ × ℝ => Q * q.2 + P * q.1) '' (O i : Set (ℕ × ℝ)))

/-- Reduced cost `R_ij = Q d_ij + P c_ij - min_j' (Q d_ij' + P c_ij')`. -/
noncomputable def redCost (i : Fin m) (q : ℕ × ℝ) : ℝ := Q * q.2 + P * q.1 - minVal O P Q i

/-- The dual value `L(B)` with `lam = P/Q`: `Q L(B) = ∑_i min_j (Q d_ij + P c_ij) - P B`. -/
noncomputable def Ldual (B : ℕ) : ℝ := ((∑ i, minVal O P Q i) - P * B) / Q

variable {O P Q}

lemma minVal_le {i : Fin m} {q : ℕ × ℝ} (hq : q ∈ O i) : minVal O P Q i ≤ Q * q.2 + P * q.1 :=
  csInf_le ((Set.Finite.image _ (Finset.finite_toSet _)).bddBelow) ⟨q, hq, rfl⟩

lemma exists_minVal {i : Fin m} (hne : (O i).Nonempty) :
    ∃ q ∈ O i, Q * q.2 + P * q.1 = minVal O P Q i := by
  have h := Set.Nonempty.csInf_mem
    (s := (fun q : ℕ × ℝ => Q * q.2 + P * q.1) '' (O i : Set (ℕ × ℝ)))
    ((Finset.coe_nonempty.2 hne).image _) (Set.Finite.image _ (Finset.finite_toSet _))
  obtain ⟨q, hq, hqe⟩ := h
  exact ⟨q, hq, hqe⟩

lemma redCost_nonneg {i : Fin m} {q : ℕ × ℝ} (hq : q ∈ O i) : 0 ≤ redCost O P Q i q := by
  unfold redCost; linarith [minVal_le (P := P) (Q := Q) hq]

/-- **T8 (1), identity** (the algebra follows the Arah port `reduced_cost_identity`, over `ℝ`):
for every selection `y`, `Q D(y) = Q L(B) + ∑ R_{i,y_i} + P (B - C(y))`. -/
theorem reduced_cost_identity (hQ : 0 < Q) (B : ℕ) (y : Sel m) :
    Q * dist y = Q * Ldual O P Q B + ∑ i, redCost O P Q i (y i) + P * ((B : ℝ) - cost y) := by
  unfold Ldual redCost dist cost
  rw [mul_div_cancel₀ _ hQ.ne']
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Weak duality in reduced-cost form: `L(B) ≤ D(y)` for feasible `y` (`P ≥ 0`). -/
lemma Ldual_le (hQ : 0 < Q) (hP : 0 ≤ P) {B : ℕ} {y : Sel m} (hy : y ∈ sel O)
    (hyB : cost y ≤ B) : Ldual O P Q B ≤ dist y := by
  rw [sel, Fintype.mem_piFinset] at hy
  have h1 := reduced_cost_identity (O := O) (P := P) hQ B y
  have h2 : 0 ≤ ∑ i, redCost O P Q i (y i) := Finset.sum_nonneg fun i _ => redCost_nonneg (hy i)
  have h3 : 0 ≤ P * ((B : ℝ) - cost y) :=
    mul_nonneg hP (by have : (cost y : ℝ) ≤ B := by exact_mod_cast hyB
                      linarith)
  by_contra hcon
  push Not at hcon
  nlinarith

/-- `L(B)` of T8 equals the dual value of T3 when `P/Q = lam_{k+1}`. -/
theorem Ldual_eq_dualL (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) (hQ : 0 < Q) (hlam : lamNext H lyr S k = P / Q) (B : ℕ) :
    Ldual O P Q B = dualL H lyr S k B := by
  obtain ⟨h0, h1, h2⟩ := lamNext_conditions hH hc hk
  have e2 : ∀ a c : ℝ, Q * (a + P / Q * c) = Q * a + P * c := fun a c => by field_simp
  have hmv : ∀ i, minVal O P Q i = Q * (stateSel H lyr k i).2 + P * (stateSel H lyr k i).1 := by
    intro i
    apply le_antisymm
    · exact minVal_le (P := P) (Q := Q) (i := i) ((hH i).mem _ (hc.pos_le hk i))
    · obtain ⟨q, hq, hqe⟩ := exists_minVal (P := P) (Q := Q) (i := i)
        ⟨_, (hH i).mem 0 (Nat.zero_le _)⟩
      rw [← hqe]
      have := layer_le hH hc hk h0 h1 h2 i q hq
      rw [hlam] at this
      have e := mul_le_mul_of_nonneg_left this hQ.le
      rw [e2, e2] at e
      exact e
  unfold Ldual dualL
  rw [Finset.sum_congr rfl fun i _ => hmv i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hD : ∑ i, (stateSel H lyr k i).2 = stD H lyr k := rfl
  have hC : ∑ i, ((stateSel H lyr k i).1 : ℝ) = (stC H lyr k : ℝ) := by
    simp [stC, cost]
  rw [hD, hC, hlam]
  field_simp
  ring

/-- Largest cost of a layer. -/
def maxCost (s : Finset (ℕ × ℝ)) : ℕ := s.sup Prod.fst

/-- Layers with index below `t`. -/
def pre (m t : ℕ) : Finset (Fin m) := univ.filter fun i => i.val < t

/-- `maxrem`: the largest total cost the layers `≥ t` can add. -/
noncomputable def maxrem (O : Fin m → Finset (ℕ × ℝ)) (t : ℕ) : ℝ :=
  ∑ i ∈ (pre m t)ᶜ, (maxCost (O i) : ℝ)

/-- **T8 (2), fixing.** Let `P ≥ 0`, `Q > 0`, `eps ≥ 0`, `thr = Q (UB - L(B) - eps)`.
If `thr ≤ 0` then `UB ≤ OPT + eps`. Otherwise every feasible `y` with `D(y) < UB - eps` satisfies
`∑ R + P (B - C(y)) < thr`, every option it uses has `R < thr`, and every prefix of layers
satisfies `R_partial + P * max 0 (B - C_partial - maxrem) < thr`. (`UB` is any real, in
particular the value of any feasible selection.) -/
theorem reduced_cost_fixing (hQ : 0 < Q) (hP : 0 ≤ P) (B : ℕ) (UB ε : ℝ) :
    (Q * (UB - Ldual O P Q B - ε) ≤ 0 → ((UB - ε : ℝ) : WithTop ℝ) ≤ OPT O B) ∧
    ∀ y ∈ sel O, cost y ≤ B → dist y < UB - ε →
      (∑ i, redCost O P Q i (y i) + P * ((B : ℝ) - cost y) < Q * (UB - Ldual O P Q B - ε)) ∧
      (∀ i, redCost O P Q i (y i) < Q * (UB - Ldual O P Q B - ε)) ∧
      ∀ t, ∑ i ∈ pre m t, redCost O P Q i (y i) +
        P * max 0 ((B : ℝ) - ∑ i ∈ pre m t, ((y i).1 : ℝ) - maxrem O t) <
          Q * (UB - Ldual O P Q B - ε) := by
  refine ⟨fun hthr => le_OPT_iff.2 fun y hy hyB => ?_, fun y hy hyB hbeat => ?_⟩
  · rw [WithTop.coe_le_coe]
    have := Ldual_le hQ hP hy hyB
    have : UB - Ldual O P Q B - ε ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    linarith
  · have hy' := hy
    rw [sel, Fintype.mem_piFinset] at hy'
    have hid := reduced_cost_identity (O := O) (P := P) hQ B y
    have hslack : 0 ≤ P * ((B : ℝ) - cost y) :=
      mul_nonneg hP (by have : (cost y : ℝ) ≤ B := by exact_mod_cast hyB
                        linarith)
    have htot : ∑ i, redCost O P Q i (y i) + P * ((B : ℝ) - cost y) <
        Q * (UB - Ldual O P Q B - ε) := by nlinarith
    have hR : ∀ i, 0 ≤ redCost O P Q i (y i) := fun i => redCost_nonneg (hy' i)
    refine ⟨htot, fun i => ?_, fun t => ?_⟩
    · have := Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ i)
      linarith
    · have hsplit : ∑ i, redCost O P Q i (y i) =
          ∑ i ∈ pre m t, redCost O P Q i (y i) + ∑ i ∈ (pre m t)ᶜ, redCost O P Q i (y i) := by
        rw [Finset.sum_add_sum_compl]
      have hrest : 0 ≤ ∑ i ∈ (pre m t)ᶜ, redCost O P Q i (y i) :=
        Finset.sum_nonneg fun i _ => hR i
      have hcsplit : (cost y : ℝ) = ∑ i ∈ pre m t, ((y i).1 : ℝ) +
          ∑ i ∈ (pre m t)ᶜ, ((y i).1 : ℝ) := by
        unfold cost; push_cast; rw [Finset.sum_add_sum_compl]
      have hmaxr : ∑ i ∈ (pre m t)ᶜ, ((y i).1 : ℝ) ≤ maxrem O t := by
        unfold maxrem
        apply Finset.sum_le_sum
        intro i _
        have : (y i).1 ≤ maxCost (O i) := Finset.le_sup (f := Prod.fst) (hy' i)
        exact_mod_cast this
      have hmax : max 0 ((B : ℝ) - ∑ i ∈ pre m t, ((y i).1 : ℝ) - maxrem O t) ≤
          (B : ℝ) - cost y := by
        apply max_le
        · have : (cost y : ℝ) ≤ B := by exact_mod_cast hyB
          linarith
        · linarith
      have := mul_le_mul_of_nonneg_left hmax hP
      linarith

/-- **T8 (3), dominance.** State `(C, R)` with `v = R - P C`. If `C1 ≤ C2` and `v1 ≤ v2`, every
completion `(ΔC, ΔR)` feasible for state 2 is feasible for state 1 and ends no worse (final value
`Q L + R + P (B - C)`). -/
theorem state_dominance (P QL : ℝ) (B : ℕ) (C1 C2 : ℕ) (R1 R2 : ℝ) (ΔC : ℕ) (ΔR : ℝ)
    (hC : C1 ≤ C2) (hv : R1 - P * C1 ≤ R2 - P * C2) (hfeas : C2 + ΔC ≤ B) :
    C1 + ΔC ≤ B ∧
      QL + (R1 + ΔR) + P * ((B : ℝ) - ((C1 + ΔC : ℕ) : ℝ)) ≤
        QL + (R2 + ΔR) + P * ((B : ℝ) - ((C2 + ΔC : ℕ) : ℝ)) := by
  refine ⟨by omega, ?_⟩
  push_cast
  nlinarith

/-- The pruning contract of the DP of T8 (4): the stage sets `T t` hold states `(C, R)`;
stage `t+1` only contains extensions of states of stage `t` by options with `R < thr`, and every
extension that satisfies the partial bound is replaced only by a state with no larger cost and no
larger `v = R - P C` (dominance). Dropping dominated states and bound-violating states, with any
tie-breaking, satisfies this contract. -/
structure DPSpec (O : Fin m → Finset (ℕ × ℝ)) (P Q : ℝ) (B : ℕ) (thr : ℝ)
    (T : ℕ → Finset (ℕ × ℝ)) : Prop where
  zero : T 0 = {(0, 0)}
  sound : ∀ t (h : t < m), ∀ s ∈ T (t + 1), ∃ s0 ∈ T t, ∃ q ∈ O ⟨t, h⟩,
    redCost O P Q ⟨t, h⟩ q < thr ∧ s = (s0.1 + q.1, s0.2 + redCost O P Q ⟨t, h⟩ q)
  complete : ∀ t (h : t < m), ∀ s0 ∈ T t, ∀ q ∈ O ⟨t, h⟩, redCost O P Q ⟨t, h⟩ q < thr →
    s0.2 + redCost O P Q ⟨t, h⟩ q + P * max 0 ((B : ℝ) - (s0.1 + q.1) - maxrem O (t + 1)) < thr →
    ∃ s' ∈ T (t + 1), s'.1 ≤ s0.1 + q.1 ∧
      s'.2 - P * s'.1 ≤ (s0.2 + redCost O P Q ⟨t, h⟩ q) - P * (s0.1 + q.1)

lemma pre_succ {t : ℕ} (h : t < m) : pre m (t + 1) = insert ⟨t, h⟩ (pre m t) := by
  ext i
  simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma not_mem_pre {t : ℕ} (h : t < m) : (⟨t, h⟩ : Fin m) ∉ pre m t := by
  simp [pre]

lemma ne_of_mem_pre {t : ℕ} (h : t < m) {i : Fin m} (hi : i ∈ pre m t) : i ≠ ⟨t, h⟩ :=
  fun e => not_mem_pre h (e ▸ hi)

lemma pre_full : pre m m = univ := by
  ext i; simp [pre]

lemma pre_zero : pre m 0 = ∅ := by
  ext i; simp [pre]

/-- Soundness of the DP: every state is realised by an actual selection. -/
lemma dp_sound (hne : ∀ i, (O i).Nonempty) {B : ℕ} {thr : ℝ} {T : ℕ → Finset (ℕ × ℝ)}
    (hT : DPSpec O P Q B thr T) :
    ∀ t ≤ m, ∀ s ∈ T t, ∃ x ∈ sel O, s.1 = ∑ i ∈ pre m t, (x i).1 ∧
      s.2 = ∑ i ∈ pre m t, redCost O P Q i (x i) := by
  intro t
  induction t with
  | zero =>
    intro _ s hs
    rw [hT.zero, Finset.mem_singleton] at hs
    subst hs
    have : ∃ x, x ∈ sel O := by
      refine ⟨fun i => (hne i).choose, ?_⟩
      rw [sel, Fintype.mem_piFinset]; exact fun i => (hne i).choose_spec
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx, by simp [pre_zero], by simp [pre_zero]⟩
  | succ t ih =>
    intro ht s hs
    obtain ⟨s0, hs0, q, hq, -, hse⟩ := hT.sound t (by omega) s hs
    obtain ⟨x, hx, h1, h2⟩ := ih (by omega) s0 hs0
    refine ⟨Function.update x ⟨t, by omega⟩ q, ?_, ?_, ?_⟩
    · rw [sel, Fintype.mem_piFinset] at hx ⊢
      intro i
      by_cases hi : i = ⟨t, by omega⟩
      · subst hi; simpa using hq
      · simpa [Function.update_of_ne hi] using hx i
    · rw [hse, pre_succ (by omega), Finset.sum_insert (not_mem_pre _)]
      simp only [Function.update_self]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h => not_mem_pre (by omega) (h ▸ hi))]]
      simp [h1, add_comm]
    · rw [hse, pre_succ (by omega), Finset.sum_insert (not_mem_pre _)]
      simp only [Function.update_self]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h => not_mem_pre (by omega) (h ▸ hi))]]
      simp [h2, add_comm]

/-- **T8 (4), correctness of the DP.** Let `T` satisfy the pruning contract, `thr = Q (UB - L - eps)`.
Then every feasible `y` with `D(y) < UB - eps` is matched by an actual feasible selection `x`
found by the DP (a state of the last stage) with `D(x) ≤ D(y)`. -/
theorem dp_complete (hne : ∀ i, (O i).Nonempty) (hQ : 0 < Q) (hP : 0 ≤ P) (B : ℕ) (UB ε : ℝ)
    {T : ℕ → Finset (ℕ × ℝ)} (hT : DPSpec O P Q B (Q * (UB - Ldual O P Q B - ε)) T)
    {y : Sel m} (hy : y ∈ sel O) (hyB : cost y ≤ B) (hbeat : dist y < UB - ε) :
    ∃ s ∈ T m, ∃ x ∈ sel O, cost x = s.1 ∧ s.1 ≤ B ∧ dist x ≤ dist y := by
  obtain ⟨-, hopt, hpart⟩ := (reduced_cost_fixing (O := O) hQ hP B UB ε).2 y hy hyB hbeat
  have hdom : ∀ t ≤ m, ∃ s ∈ T t, (s.1 : ℝ) ≤ ∑ i ∈ pre m t, ((y i).1 : ℝ) ∧
      s.2 - P * s.1 ≤ ∑ i ∈ pre m t, redCost O P Q i (y i) - P * ∑ i ∈ pre m t, ((y i).1 : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨(0, 0), by rw [hT.zero]; simp, by simp [pre_zero], by simp [pre_zero]⟩
    | succ t ih =>
      intro ht
      have htm : t < m := by omega
      obtain ⟨s0, hs0, h1, h2⟩ := ih (by omega)
      have hyt : y ⟨t, htm⟩ ∈ O ⟨t, htm⟩ := by
        have := hy; rw [sel, Fintype.mem_piFinset] at this; exact this _
      have hRq := hopt ⟨t, htm⟩
      have hbd := hpart (t + 1)
      rw [pre_succ htm, Finset.sum_insert (not_mem_pre htm),
        Finset.sum_insert (not_mem_pre htm)] at hbd ⊢
      set Cy := ∑ i ∈ pre m t, ((y i).1 : ℝ) with hCy
      set Ry := ∑ i ∈ pre m t, redCost O P Q i (y i) with hRy
      set Rq := redCost O P Q ⟨t, htm⟩ (y ⟨t, htm⟩) with hRqdef
      have hA : (s0.1 : ℝ) ≤ Cy := h1
      have hcomp : s0.2 + Rq + P * max 0 ((B : ℝ) - ((s0.1 : ℝ) + ((y ⟨t, htm⟩).1 : ℝ)) -
          maxrem O (t + 1)) < Q * (UB - Ldual O P Q B - ε) := by
        have hmx : max 0 ((B : ℝ) - ((s0.1 : ℝ) + ((y ⟨t, htm⟩).1 : ℝ)) - maxrem O (t + 1)) ≤
            max 0 ((B : ℝ) - (((y ⟨t, htm⟩).1 : ℝ) + Cy) - maxrem O (t + 1)) + (Cy - s0.1) := by
          apply max_le
          · have := le_max_left 0 ((B : ℝ) - (((y ⟨t, htm⟩).1 : ℝ) + Cy) - maxrem O (t + 1))
            linarith
          · have := le_max_right 0 ((B : ℝ) - (((y ⟨t, htm⟩).1 : ℝ) + Cy) - maxrem O (t + 1))
            linarith
        have := mul_le_mul_of_nonneg_left hmx hP
        nlinarith
      obtain ⟨s', hs', hs'1, hs'2⟩ := hT.complete t htm s0 hs0 (y ⟨t, htm⟩) hyt hRq (by
        simpa using hcomp)
      refine ⟨s', hs', ?_, ?_⟩
      · have : (s'.1 : ℝ) ≤ (s0.1 : ℝ) + (y ⟨t, htm⟩).1 := by exact_mod_cast hs'1
        linarith
      · have : s'.2 - P * (s'.1 : ℝ) ≤ s0.2 + Rq - P * ((s0.1 : ℝ) + (y ⟨t, htm⟩).1) := by
          have := hs'2; push_cast at this; exact this
        nlinarith
  obtain ⟨s, hs, h1, h2⟩ := hdom m le_rfl
  obtain ⟨x, hx, hx1, hx2⟩ := dp_sound hne hT m le_rfl s hs
  rw [pre_full] at h1 h2 hx1 hx2
  have hcy : s.1 ≤ cost y := by
    have : (s.1 : ℝ) ≤ cost y := by simpa [cost] using h1
    exact_mod_cast this
  have hcx : cost x = s.1 := by rw [hx1]; rfl
  refine ⟨s, hs, x, hx, hcx, hcy.trans hyB, ?_⟩
  have idx := reduced_cost_identity (O := O) (P := P) hQ B x
  have idy := reduced_cost_identity (O := O) (P := P) hQ B y
  have hcxR : (cost x : ℝ) = s.1 := by rw [hcx]
  have hcyR : ∑ i, ((y i).1 : ℝ) = (cost y : ℝ) := by simp [cost]
  rw [hx2] at h2
  rw [hcyR] at h2
  have hxs : ∑ i, redCost O P Q i (x i) = s.2 := hx2.symm
  have : Q * dist x ≤ Q * dist y := by
    rw [idx, idy, hxs, hcxR]
    nlinarith
  exact le_of_mul_le_mul_left this hQ

end T8


section T8cor

variable {O : Fin m → Finset (ℕ × ℝ)} {P Q : ℝ}

lemma exists_opt_selection {B : ℕ} (h : ∃ x ∈ sel O, cost x ≤ B) :
    ∃ y ∈ sel O, cost y ≤ B ∧ OPT O B = ((dist y : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨x, hx, hxB⟩ := h
  have hne : ((sel O).filter fun x => cost x ≤ B).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, hxB⟩⟩
  obtain ⟨y, hy, hyy⟩ := Finset.exists_mem_eq_inf _ hne (fun x => ((dist x : ℝ) : WithTop ℝ))
  have := Finset.mem_filter.1 hy
  exact ⟨y, this.1, this.2, hyy⟩

/-- **T8 (4), returned selection.** With an incumbent `xU` (feasible, `D(xU) = UB`), `ε ≥ 0` and a
DP satisfying the pruning contract, the selection returned (the incumbent, or the realisation of a
last-stage state) is feasible with `D ≤ OPT + ε`, and `D = OPT` when `ε = 0`. -/
theorem solver_correct (hne : ∀ i, (O i).Nonempty) (hQ : 0 < Q) (hP : 0 ≤ P) (B : ℕ) (UB ε : ℝ)
    (hε : 0 ≤ ε) {T : ℕ → Finset (ℕ × ℝ)}
    (hT : DPSpec O P Q B (Q * (UB - Ldual O P Q B - ε)) T)
    {xU : Sel m} (hxU : xU ∈ sel O) (hxUB : cost xU ≤ B) (hUB : dist xU = UB) :
    ∃ x ∈ sel O, cost x ≤ B ∧ (x = xU ∨ ∃ s ∈ T m, cost x = s.1) ∧
      ((dist x : ℝ) : WithTop ℝ) ≤ OPT O B + ((ε : ℝ) : WithTop ℝ) ∧
      (ε = 0 → OPT O B = ((dist x : ℝ) : WithTop ℝ)) := by
  obtain ⟨y, hy, hyB, hyo⟩ := exists_opt_selection ⟨xU, hxU, hxUB⟩
  by_cases hlt : dist y < UB - ε
  · obtain ⟨s, hs, x, hx, hcx, hsB, hxy⟩ := dp_complete hne hQ hP B UB ε hT hy hyB hlt
    have hxB : cost x ≤ B := hcx ▸ hsB
    have h1 : OPT O B ≤ ((dist x : ℝ) : WithTop ℝ) := OPT_le hx hxB
    refine ⟨x, hx, hxB, Or.inr ⟨s, hs, hcx⟩, ?_, fun he => ?_⟩
    · rw [hyo, ← WithTop.coe_add, WithTop.coe_le_coe]; linarith
    · have h1' : dist y ≤ dist x := by rw [hyo] at h1; exact_mod_cast h1
      rw [hyo]; exact congrArg _ (le_antisymm h1' hxy)
  · push Not at hlt
    refine ⟨xU, hxU, hxUB, Or.inl rfl, ?_, fun he => ?_⟩
    · rw [hyo, ← WithTop.coe_add, WithTop.coe_le_coe]; linarith
    · have h1 : OPT O B ≤ ((dist xU : ℝ) : WithTop ℝ) := OPT_le hxU hxUB
      have h1' : dist y ≤ dist xU := by rw [hyo] at h1; exact_mod_cast h1
      rw [he] at hlt
      rw [hyo]; exact congrArg _ (by linarith)

end T8cor

/-! ## T5 (divisibility chain) -/

section T5

variable (O : Fin m → Finset (ℕ × ℝ)) (u : ℕ → ℕ) (R : ℕ)

/-- `r_i = u_{i+1}/u_i`, `r_m = 1`. -/
def ratio (m : ℕ) (u : ℕ → ℕ) (t : ℕ) : ℕ := if t + 1 < m then u (t + 1) / u t else 1

/-- One stage of the chain DP: from `(P, v)` and an option with `t = (c - c_min)/u ≤ P` go to
`P' = ⌊(P - t)/r⌋` with value `v + d`, keeping the minimum value per `P'`. -/
noncomputable def dpStage (L : Finset (ℕ × ℝ)) (u r R : ℕ) (V : ℕ → WithTop ℝ) (P' : ℕ) :
    WithTop ℝ :=
  ((range (R + 1)) ×ˢ L).inf fun pq =>
    if (pq.2.1 - minCost L) / u ≤ pq.1 ∧ (pq.1 - (pq.2.1 - minCost L) / u) / r = P' then
      V pq.1 + ((pq.2.2 : ℝ) : WithTop ℝ) else ⊤

/-- Values of the chain DP after `t` stages, indexed by the state `P`. Start `P_1 = ⌊R/u_1⌋`,
value `0`. -/
noncomputable def dpVal : ℕ → ℕ → WithTop ℝ
  | 0 => fun P => if P = R / u 0 then 0 else ⊤
  | t + 1 => if h : t < m then dpStage (O ⟨t, h⟩) (u t) (ratio m u t) R (dpVal t) else dpVal t

/-- The DP optimum: the minimum value after the last stage. -/
noncomputable def dpOpt : WithTop ℝ := (range (R + 1)).inf (dpVal O u R m)

/-- Increment spent by layers `< t`. -/
noncomputable def incr (t : ℕ) (y : Sel m) : ℕ := ∑ i ∈ pre m t, ((y i).1 - minCost (O i))

/-- Unit of the state at stage `t`. -/
def wt (m : ℕ) (u : ℕ → ℕ) (t : ℕ) : ℕ := u (min t (m - 1))

variable {O u R}

lemma wt_succ (hdiv : ∀ t, t + 1 < m → u t ∣ u (t + 1)) {t : ℕ} (ht : t < m) :
    wt m u t = u t ∧ wt m u (t + 1) = wt m u t * ratio m u t := by
  have h1 : wt m u t = u t := by unfold wt; congr 1; omega
  refine ⟨h1, ?_⟩
  unfold wt ratio
  by_cases h : t + 1 < m
  · rw [if_pos h]
    have : min (t + 1) (m - 1) = t + 1 := by omega
    have h2 : min t (m - 1) = t := by omega
    rw [this, h2]
    exact (Nat.mul_div_cancel' (hdiv t h)).symm
  · rw [_root_.if_neg h]
    have : min (t + 1) (m - 1) = t := by omega
    have h2 : min t (m - 1) = t := by omega
    rw [this, h2]; simp

lemma incr_succ {t : ℕ} (h : t < m) (y : Sel m) :
    incr O (t + 1) y = incr O t y + ((y ⟨t, h⟩).1 - minCost (O ⟨t, h⟩)) := by
  unfold incr
  rw [pre_succ h, Finset.sum_insert (not_mem_pre h), add_comm]

/-- The nested-floor step of T5. -/
lemma chain_arith {S R w r tq : ℕ} (hw : 0 < w) (hS : S ≤ R) :
    (tq ≤ (R - S) / w ↔ S + tq * w ≤ R) ∧
    (S + tq * w ≤ R → ((R - S) / w - tq) / r = (R - (S + tq * w)) / (w * r)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Nat.le_div_iff_mul_le hw]; omega
  · rw [← Nat.div_div_eq_div_mul]
    congr 1
    have h2 : (R - S) / w - tq = (R - S - w * tq) / w := by
      rw [Nat.sub_mul_div]
    rw [h2]
    congr 1
    rw [mul_comm w tq]; omega

lemma dp_complete_chain (hu : ∀ t < m, 0 < u t) (hdiv : ∀ t, t + 1 < m → u t ∣ u (t + 1))
    (hdivu : ∀ i : Fin m, ∀ q ∈ O i, u i.val ∣ q.1 - minCost (O i)) :
    ∀ t ≤ m, ∀ y ∈ sel O, incr O t y ≤ R →
      dpVal O u R t ((R - incr O t y) / wt m u t) ≤ ((∑ i ∈ pre m t, (y i).2 : ℝ) : WithTop ℝ) := by
  intro t
  induction t with
  | zero =>
    intro _ y _ _
    simp [dpVal, pre_zero, incr, wt]
  | succ t ih =>
    intro ht y hy hR
    have htm : t < m := by omega
    have hy' := hy
    rw [sel, Fintype.mem_piFinset] at hy'
    have hinc := incr_succ (O := O) htm y
    have hR0 : incr O t y ≤ R := by omega
    obtain ⟨hw1, hw2⟩ := wt_succ hdiv htm
    have hwpos : 0 < wt m u t := hw1 ▸ hu t htm
    have hd : u t ∣ (y ⟨t, htm⟩).1 - minCost (O ⟨t, htm⟩) := hdivu ⟨t, htm⟩ _ (hy' _)
    set X := (y ⟨t, htm⟩).1 - minCost (O ⟨t, htm⟩) with hX
    set tq := X / u t with htq
    have hXeq : X = tq * wt m u t := by rw [hw1]; exact (Nat.div_mul_cancel hd).symm
    have harith := chain_arith (R := R) (S := incr O t y) (w := wt m u t) (r := ratio m u t)
      (tq := tq) hwpos hR0
    have hfit : incr O t y + tq * wt m u t ≤ R := by
      have := hR; rw [hinc] at this; omega
    have hP := ih (by omega) y hy hR0
    unfold dpVal
    rw [dif_pos htm]
    unfold dpStage
    have hle : (∑ i ∈ pre m (t + 1), (y i).2) = (y ⟨t, htm⟩).2 + ∑ i ∈ pre m t, (y i).2 := by
      rw [pre_succ htm, Finset.sum_insert (not_mem_pre htm)]
    have hcond : tq ≤ (R - incr O t y) / wt m u t ∧
        ((R - incr O t y) / wt m u t - tq) / ratio m u t =
          (R - incr O (t + 1) y) / wt m u (t + 1) := by
      refine ⟨(harith.1).2 hfit, ?_⟩
      rw [hw2, hinc, hXeq]
      exact harith.2 hfit
    refine (Finset.inf_le (f := fun pq : ℕ × (ℕ × ℝ) =>
        if (pq.2.1 - minCost (O ⟨t, htm⟩)) / u t ≤ pq.1 ∧
          (pq.1 - (pq.2.1 - minCost (O ⟨t, htm⟩)) / u t) / ratio m u t =
            (R - incr O (t + 1) y) / wt m u (t + 1) then
          dpVal O u R t pq.1 + ((pq.2.2 : ℝ) : WithTop ℝ) else ⊤)
      (b := ((R - incr O t y) / wt m u t, y ⟨t, htm⟩)) ?_).trans ?_
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))), hy' _⟩
    · rw [_root_.if_pos hcond, hle, WithTop.coe_add]
      exact (add_le_add_left hP _).trans (le_of_eq (add_comm _ _))

lemma dp_sound_chain (hne : ∀ i, (O i).Nonempty) (hu : ∀ t < m, 0 < u t)
    (hdiv : ∀ t, t + 1 < m → u t ∣ u (t + 1))
    (hdivu : ∀ i : Fin m, ∀ q ∈ O i, u i.val ∣ q.1 - minCost (O i)) :
    ∀ t ≤ m, ∀ P, dpVal O u R t P = ⊤ ∨ ∃ y ∈ sel O, incr O t y ≤ R ∧
      (R - incr O t y) / wt m u t = P ∧
      dpVal O u R t P = ((∑ i ∈ pre m t, (y i).2 : ℝ) : WithTop ℝ) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _ P
    by_cases hP : P = R / u 0
    · right
      have : ∃ x, x ∈ sel O := by
        refine ⟨fun i => (hne i).choose, ?_⟩
        rw [sel, Fintype.mem_piFinset]; exact fun i => (hne i).choose_spec
      obtain ⟨x, hx⟩ := this
      refine ⟨x, hx, by simp [incr, pre_zero], ?_, ?_⟩
      · simp [incr, pre_zero, wt, hP]
      · simp [dpVal, hP, pre_zero]
    · left; simp [dpVal, hP]
  | succ t ih =>
    intro ht P'
    have htm : t < m := by omega
    unfold dpVal
    rw [dif_pos htm]
    unfold dpStage
    by_cases hnon : (((range (R + 1)) ×ˢ O ⟨t, htm⟩).Nonempty)
    · obtain ⟨pq, hpq, heq⟩ := Finset.exists_mem_eq_inf _ hnon
        (fun pq : ℕ × (ℕ × ℝ) =>
          if (pq.2.1 - minCost (O ⟨t, htm⟩)) / u t ≤ pq.1 ∧
            (pq.1 - (pq.2.1 - minCost (O ⟨t, htm⟩)) / u t) / ratio m u t = P' then
            dpVal O u R t pq.1 + ((pq.2.2 : ℝ) : WithTop ℝ) else ⊤)
      rw [heq]
      by_cases hcond : (pq.2.1 - minCost (O ⟨t, htm⟩)) / u t ≤ pq.1 ∧
          (pq.1 - (pq.2.1 - minCost (O ⟨t, htm⟩)) / u t) / ratio m u t = P'
      · rw [_root_.if_pos hcond]
        rcases ih (by omega) pq.1 with hT | ⟨y, hy, hyR, hyP, hyv⟩
        · left; rw [hT]; simp
        · right
          obtain ⟨hpq1, hpq2⟩ := Finset.mem_product.1 hpq
          have hy' := hy
          rw [sel, Fintype.mem_piFinset] at hy'
          set x' : Sel m := Function.update y ⟨t, htm⟩ pq.2 with hx'
          have hx'sel : x' ∈ sel O := by
            rw [sel, Fintype.mem_piFinset]
            intro i
            by_cases hi : i = ⟨t, htm⟩
            · subst hi; simpa [hx'] using hpq2
            · simpa [hx', Function.update_of_ne hi] using hy' i
          have hinc : incr O (t + 1) x' = incr O t y + (pq.2.1 - minCost (O ⟨t, htm⟩)) := by
            rw [incr_succ htm]
            simp only [hx', Function.update_self]
            congr 1
            unfold incr
            exact Finset.sum_congr rfl fun i hi => by
              rw [Function.update_of_ne (ne_of_mem_pre htm hi)]
          obtain ⟨hw1, hw2⟩ := wt_succ hdiv htm
          have hwpos : 0 < wt m u t := hw1 ▸ hu t htm
          have hd : u t ∣ pq.2.1 - minCost (O ⟨t, htm⟩) := hdivu ⟨t, htm⟩ _ hpq2
          set X := pq.2.1 - minCost (O ⟨t, htm⟩) with hX
          set tq := X / u t with htq
          have hXeq : X = tq * wt m u t := by rw [hw1]; exact (Nat.div_mul_cancel hd).symm
          have harith := chain_arith (R := R) (S := incr O t y) (w := wt m u t)
            (r := ratio m u t) (tq := tq) hwpos hyR
          have hfit : incr O t y + tq * wt m u t ≤ R := by
            apply (harith.1).1
            rw [hyP]; exact hcond.1
          have hfit' : incr O (t + 1) x' ≤ R := by
            rw [hinc]; omega
          refine ⟨x', hx'sel, hfit', ?_, ?_⟩
          · rw [hw2, hinc, hXeq, ← harith.2 hfit, hyP]
            exact hcond.2
          · rw [hyv]
            have hle : (∑ i ∈ pre m (t + 1), (x' i).2) =
                pq.2.2 + ∑ i ∈ pre m t, (y i).2 := by
              rw [pre_succ htm, Finset.sum_insert (not_mem_pre htm)]
              simp only [hx', Function.update_self]
              congr 1
              exact Finset.sum_congr rfl fun i hi => by
                rw [Function.update_of_ne (ne_of_mem_pre htm hi)]
            rw [hle, WithTop.coe_add, add_comm]
      · left; rw [_root_.if_neg hcond]
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hnon
      rw [hnon]; simp

/-- **T5 (divisibility chain; exact for arbitrary distortions).** Let `u_i > 0` divide every
`c_ij - c_i0` of layer `i` (e.g. the gcd, when positive; units that are valid common divisors
also work) with `u_0 ∣ u_1 ∣ ... ∣ u_{m-1}` (layers in sorted order), and `R = B - C0 ≥ 0`.
The DP with states `P`, start `P = ⌊R/u_0⌋` with value `0`, transitions
`P' = ⌊(P - t)/r_i⌋` for options with `t = (c_ij - c_i0)/u_i ≤ P`, keeping the minimum value per
`P'`, returns after the last stage `OPT(B)`. Distortions are arbitrary reals. -/
theorem chain_dp_exact (hne : ∀ i, (O i).Nonempty) (hu : ∀ t < m, 0 < u t)
    (hdiv : ∀ t, t + 1 < m → u t ∣ u (t + 1))
    (hdivu : ∀ i : Fin m, ∀ q ∈ O i, u i.val ∣ q.1 - minCost (O i)) {B : ℕ} (hB : C0 O ≤ B)
    (hR : R = B - C0 O) : dpOpt O u R = OPT O B := by
  have hinc_cost : ∀ y ∈ sel O, cost y = C0 O + incr O m y := by
    intro y hy
    have hy' := hy
    rw [sel, Fintype.mem_piFinset] at hy'
    unfold incr cost C0
    rw [pre_full, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have := minCost_le (hy' i); omega
  apply le_antisymm
  · refine le_OPT_iff.2 fun y hy hyB => ?_
    have hS : incr O m y ≤ R := by have := hinc_cost y hy; omega
    have h1 := dp_complete_chain hu hdiv hdivu m le_rfl y hy hS
    rw [pre_full] at h1
    have hd : ((∑ i, (y i).2 : ℝ) : WithTop ℝ) = ((dist y : ℝ) : WithTop ℝ) := rfl
    rw [hd] at h1
    refine le_trans ?_ h1
    exact Finset.inf_le (f := dpVal O u R m) (Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))))
  · classical
    by_cases htop : dpOpt O u R = ⊤
    · rw [htop]; exact le_top
    · unfold dpOpt at *
      obtain ⟨P, hP, hPe⟩ := Finset.exists_mem_eq_inf (range (R + 1)) ⟨0, by simp⟩ (dpVal O u R m)
      rw [hPe] at htop ⊢
      rcases dp_sound_chain hne hu hdiv hdivu m le_rfl P with h | ⟨y, hy, hyR, -, hyv⟩
      · exact absurd h htop
      · rw [hyv, pre_full]
        have hd : ((∑ i, (y i).2 : ℝ) : WithTop ℝ) = ((dist y : ℝ) : WithTop ℝ) := rfl
        rw [hd]
        exact OPT_le hy (by have := hinc_cost y hy; omega)

end T5


/-! ## Counterexamples: helper lemmas -/

/-- Characterisation of `OPT` by an optimal selection (finite value). -/
lemma opt_eq_of {O : Fin m → Finset (ℕ × ℝ)} {B : ℕ} {v : ℝ} {x : Sel m} (hx : x ∈ sel O)
    (hxB : cost x ≤ B) (hxv : dist x = v)
    (hmin : ∀ y ∈ sel O, cost y ≤ B → v ≤ dist y) : OPT O B = ((v : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · rw [← hxv]; exact OPT_le hx hxB
  · exact le_OPT_iff.2 fun y hy hyB => WithTop.coe_le_coe.2 (hmin y hy hyB)

/-- A layer all of whose options are the vertices of a convex chain is its own hull. -/
lemma isHull_of_chain {n : ℕ} {H : ℕ → ℕ × ℝ} {O : Finset (ℕ × ℝ)}
    (hO : ∀ q, q ∈ O ↔ ∃ j ≤ n, H j = q)
    (hc : ∀ j < n, (H j).1 < (H (j + 1)).1) (hd : ∀ j < n, (H (j + 1)).2 < (H j).2)
    (hs : ∀ e e', e ≤ e' → e' < n → slope H e' ≤ slope H e) : IsHull O n H := by
  have hinc : ∀ j < n, ∀ lam : ℝ, (H (j + 1)).2 + lam * (H (j + 1)).1 -
      ((H j).2 + lam * (H j).1) = (((H (j + 1)).1 : ℝ) - (H j).1) * (lam - slope H j) := by
    intro j hj lam
    have hpos : (0 : ℝ) < ((H (j + 1)).1 : ℝ) - (H j).1 := by
      have : ((H j).1 : ℝ) < (H (j + 1)).1 := by exact_mod_cast hc j hj
      linarith
    unfold slope
    field_simp
    ring
  refine ⟨fun j hj => (hO _).2 ⟨j, hj, rfl⟩, hc, hd, hs, ?_, ?_⟩
  · intro j hj lam h0 hlo hhi q hq
    obtain ⟨l, hl, rfl⟩ := (hO q).1 hq
    have hcpos : ∀ e < n, (0 : ℝ) < ((H (e + 1)).1 : ℝ) - (H e).1 := fun e he => by
      have : ((H e).1 : ℝ) < (H (e + 1)).1 := by exact_mod_cast hc e he
      linarith
    -- upward: l ≥ j
    have up : ∀ k, j + k ≤ n → (H j).2 + lam * (H j).1 ≤ (H (j + k)).2 + lam * (H (j + k)).1 := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hinc (j + k) (by omega) lam
        have h3 : slope H (j + k) ≤ lam := (hs j (j + k) (by omega) (by omega)).trans (hlo (by omega))
        have h4 := hcpos (j + k) (by omega)
        have : 0 ≤ (((H (j + k + 1)).1 : ℝ) - (H (j + k)).1) * (lam - slope H (j + k)) :=
          mul_nonneg h4.le (by linarith)
        rw [← add_assoc] at *
        linarith
    -- downward: l ≤ j
    have down : ∀ k, k ≤ j → (H j).2 + lam * (H j).1 ≤ (H (j - k)).2 + lam * (H (j - k)).1 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hj1 : j - k = (j - (k + 1)) + 1 := by omega
        have h2 := hinc (j - (k + 1)) (by omega) lam
        have h3 : lam ≤ slope H (j - (k + 1)) :=
          (hhi (by omega)).trans (hs (j - (k + 1)) (j - 1) (by omega) (by omega))
        have h4 := hcpos (j - (k + 1)) (by omega)
        have : (((H (j - (k + 1) + 1)).1 : ℝ) - (H (j - (k + 1))).1) * (lam - slope H (j - (k + 1)))
            ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4.le (by linarith)
        rw [hj1] at h1
        linarith
    by_cases hlj : j ≤ l
    · have := up (l - j) (by omega)
      rwa [show j + (l - j) = l by omega] at this
    · have := down (j - l) (by omega)
      rwa [show j - (j - l) = l by omega] at this
  · intro q hq _
    exact (hO q).1 hq.1



/-! ## Counterexamples (Section 3 of PROOF.md) -/

noncomputable section Examples

/-- A list read as a vertex function. -/
def lv (l : List (ℕ × ℝ)) (j : ℕ) : ℕ × ℝ := l.getD j (0, 0)

lemma mem_toFinset_iff_lv (l : List (ℕ × ℝ)) {n : ℕ} (hl : l.length = n + 1) (q : ℕ × ℝ) :
    q ∈ l.toFinset ↔ ∃ j ≤ n, lv l j = q := by
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    exact ⟨j, by omega, by simp [lv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩
  · rintro ⟨j, hj, rfl⟩
    have : j < l.length := by omega
    simp [lv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

/-- A layer given by a list of vertices of a convex chain is its own hull. -/
lemma isHull_of_list (l : List (ℕ × ℝ)) {n : ℕ} (hl : l.length = n + 1)
    (hc : ∀ j < n, (lv l j).1 < (lv l (j + 1)).1) (hd : ∀ j < n, (lv l (j + 1)).2 < (lv l j).2)
    (hs : ∀ e e', e ≤ e' → e' < n → slope (lv l) e' ≤ slope (lv l) e) :
    IsHull l.toFinset n (lv l) :=
  isHull_of_chain (mem_toFinset_iff_lv l hl) hc hd hs

/-- C1 data. -/
def c1A : List (ℕ × ℝ) := [(1, 100), (2, 70), (3, 41), (4, 40)]
def c1B : List (ℕ × ℝ) := [(2, 100), (4, 50), (6, 25)]
def c1O : Fin 2 → Finset (ℕ × ℝ) := ![c1A.toFinset, c1B.toFinset]
def c1H : Fin 2 → ℕ → ℕ × ℝ := ![lv c1A, lv c1B]
def c1n : Fin 2 → ℕ := ![3, 2]
def c1lyr : ℕ → Fin 2 := fun k => [0, 0, 1, 1, 0].getD k 0

lemma c1_hull : ∀ i, IsHull (c1O i) (c1n i) (c1H i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show IsHull c1A.toFinset 3 (lv c1A)
    refine isHull_of_list c1A (by simp [c1A]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, c1A]
    · intro j hj; interval_cases j <;> norm_num [lv, c1A]
    · intro e e' hee he'
      interval_cases e' <;> interval_cases e <;> norm_num [slope, lv, c1A] <;> omega
  · show IsHull c1B.toFinset 2 (lv c1B)
    refine isHull_of_list c1B (by simp [c1B]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, c1B]
    · intro j hj; interval_cases j <;> norm_num [lv, c1B]
    · intro e e' hee he'
      interval_cases e' <;> interval_cases e <;> norm_num [slope, lv, c1B] <;> omega


lemma c1_steps : stepSl c1H c1lyr 0 = 30 ∧ stepSl c1H c1lyr 1 = 29 ∧ stepSl c1H c1lyr 2 = 25 ∧
    stepSl c1H c1lyr 3 = 25 / 2 ∧ stepSl c1H c1lyr 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : posOf c1lyr 0 (c1lyr 0) = 0 := by decide
    have h2 : c1lyr 0 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c1H, lv, c1A]
  · have : posOf c1lyr 1 (c1lyr 1) = 1 := by decide
    have h2 : c1lyr 1 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c1H, lv, c1A]
  · have : posOf c1lyr 2 (c1lyr 2) = 0 := by decide
    have h2 : c1lyr 2 = 1 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c1H, lv, c1B]
  · have : posOf c1lyr 3 (c1lyr 3) = 1 := by decide
    have h2 : c1lyr 3 = 1 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c1H, lv, c1B]
  · have : posOf c1lyr 4 (c1lyr 4) = 2 := by decide
    have h2 : c1lyr 4 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c1H, lv, c1A]

lemma c1_chain : IsChain c1n c1H 5 c1lyr := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := c1_steps
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have hk4 : k < 4 := by omega
    interval_cases k <;> simp [e0, e1, e2, e3, e4] <;> norm_num
  · intro i; fin_cases i <;> decide

theorem c1_skip : skipValue c1H c1lyr 5 6 = 140 := by
  simp [skipValue, skipRun, c1H, c1lyr, lv, c1A, c1B, Fin.sum_univ_two]
  norm_num


lemma c1_opt : OPT c1O 6 = ((120 : ℝ) : WithTop ℝ) := by
  refine opt_eq_of (x := (![(2, 70), (4, 50)] : Sel 2)) ?_ ?_ ?_ ?_
  · rw [sel, Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [c1O, c1A, c1B]
  · simp [cost, Fin.sum_univ_two]
  · simp [dist, Fin.sum_univ_two]; norm_num
  · intro y hy hyB
    rw [sel, Fintype.mem_piFinset] at hy
    have h0 := hy 0
    have h1 := hy 1
    simp [c1O, c1A, c1B] at h0 h1
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      simp [cost, dist, Fin.sum_univ_two, h0, h1] at hyB ⊢ <;> norm_num

/-- **C1 (divisibility does not make greedy exact).** Layers `A = [(1,100),(2,70),(3,41),(4,40)]`
and `B = [(2,100),(4,50),(6,25)]`, `B = 6`: `OPT = 120`, the hull-greedy prefix (state 2, cost 5)
has `D = 141`, greedy-skip `140`, dual bound `116`; the chain DP returns `120`. -/
theorem counterexample_C1 :
    OPT c1O 6 = ((120 : ℝ) : WithTop ℝ) ∧
    (stC c1H c1lyr 2 = 5 ∧ stD c1H c1lyr 2 = 141 ∧ stC c1H c1lyr 3 = 7) ∧
    skipValue c1H c1lyr 5 6 = 140 ∧ dualL c1H c1lyr 5 2 6 = 116 ∧
    dpOpt c1O (fun t => if t = 0 then 1 else 2) 3 = ((120 : ℝ) : WithTop ℝ) := by
  have p20 : posOf c1lyr 2 0 = 2 := by decide
  have p21 : posOf c1lyr 2 1 = 0 := by decide
  have p30 : posOf c1lyr 3 0 = 2 := by decide
  have p31 : posOf c1lyr 3 1 = 1 := by decide
  refine ⟨c1_opt, ⟨?_, ?_, ?_⟩, c1_skip, ?_, ?_⟩
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p20, p21, c1H, lv, c1A, c1B]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, p20, p21, c1H, lv, c1A, c1B]; norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p30, p31, c1H, lv, c1A, c1B]
  · obtain ⟨-, -, e2, -⟩ := c1_steps
    unfold dualL lamNext
    have hl : (if 2 < 5 then stepSl c1H c1lyr 2 else 0) = 25 := by simp [e2]
    rw [hl]
    simp [stC, stD, cost, dist, stateSel, Fin.sum_univ_two, p20, p21, c1H, lv, c1A, c1B]
    norm_num
  · have hmin : ∀ i, minCost (c1O i) = (c1H i 0).1 := fun i => hull_minCost (c1_hull i)
    have hC0 : C0 c1O = 3 := by
      simp [C0, Fin.sum_univ_two, hmin, c1H, lv, c1A, c1B]
    have := chain_dp_exact (O := c1O) (u := fun t => if t = 0 then 1 else 2) (R := 3)
      (B := 6) ?_ ?_ ?_ ?_ (by omega) (by omega)
    · rw [this, c1_opt]
    · intro i; fin_cases i <;> simp [c1O, c1A, c1B]
    · intro t ht; split_ifs <;> omega
    · intro t ht
      have : t = 0 := by omega
      subst this; simp
    · intro i q hq
      fin_cases i
      · simp [c1O, c1A] at hq
        simp [hmin, c1H, lv, c1A]
      · simp [c1O, c1B] at hq
        rcases hq with rfl | rfl | rfl <;> simp [hmin, c1H, lv, c1B]

/-! ### C2: a non-convex layer -/

def c2L : List (ℕ × ℝ) := [(2, 100), (3, 90), (4, 60)]
def c2h : List (ℕ × ℝ) := [(2, 100), (4, 60)]
def c2O : Fin 1 → Finset (ℕ × ℝ) := fun _ => c2L.toFinset
def c2H : Fin 1 → ℕ → ℕ × ℝ := fun _ => lv c2h
def c2n : Fin 1 → ℕ := fun _ => 1
def c2lyr : ℕ → Fin 1 := fun _ => 0

lemma c2_slope : slope (lv c2h) 0 = 20 := by norm_num [slope, lv, c2h]

lemma c2_hull : IsHull c2L.toFinset 1 (lv c2h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; interval_cases j <;> simp [lv, c2h, c2L]
  · intro j hj; interval_cases j; norm_num [lv, c2h]
  · intro j hj; interval_cases j; norm_num [lv, c2h]
  · intro e e' hee he'; interval_cases e'; interval_cases e; exact le_rfl
  · intro j hj lam h0 hlo hhi q hq
    simp [c2L] at hq
    interval_cases j
    · have := hlo (by norm_num); rw [c2_slope] at this
      rcases hq with rfl | rfl | rfl <;> norm_num [lv, c2h] <;> linarith
    · have := hhi (by norm_num); simp only [Nat.add_one_sub_one, Nat.zero_add] at this
      norm_num at this; rw [c2_slope] at this
      rcases hq with rfl | rfl | rfl <;> norm_num [lv, c2h] <;> linarith
  · rintro q ⟨hq, hmin⟩ ⟨lam, hlam, hl⟩
    have hq' := hq
    simp [c2L] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp [lv, c2h]⟩
    · exfalso
      have h1 := hl (2, 100) (by simp [c2L])
      have h2 := hl (4, 60) (by simp [c2L])
      norm_num at h1 h2
      linarith
    · exact ⟨1, by norm_num, by simp [lv, c2h]⟩

lemma c2_chain : IsChain c2n c2H 1 c2lyr := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k; decide
  · intro k hk; omega
  · intro i; fin_cases i; decide

lemma c2_not_convex : ¬ LayerConvex c2L.toFinset := by
  intro h
  have := h (3, 90) ⟨by simp [c2L], fun q' hq' hle => by
    simp [c2L] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact absurd hle (by norm_num [Prod.le_def])
    · rfl
    · exact absurd hle (by norm_num [Prod.le_def])⟩
  obtain ⟨lam, hlam, hl⟩ := this
  have h1 := hl (2, 100) (by simp [c2L])
  have h2 := hl (4, 60) (by simp [c2L])
  norm_num at h1 h2
  linarith

/-- **C2 (non-convex layer).** One layer `[(2,100),(3,90),(4,60)]`, `B = 3`: `OPT = 90` (the
3-bit option), the hull greedy gives `100`, the dual bound is `80`; the chain DP and the
sandwich DP are exact. -/
theorem counterexample_C2 :
    OPT c2O 3 = ((90 : ℝ) : WithTop ℝ) ∧
    (stC c2H c2lyr 0 = 2 ∧ stD c2H c2lyr 0 = 100 ∧ stC c2H c2lyr 1 = 4) ∧
    dualL c2H c2lyr 1 0 3 = 80 ∧ ¬ LayerConvex (c2O 0) ∧
    dpOpt c2O (fun _ => 1) 1 = ((90 : ℝ) : WithTop ℝ) ∧
    OPT (floorInst 1 c2O) (3 / 1) = ((90 : ℝ) : WithTop ℝ) ∧
    OPT (ceilInst 1 c2O) (3 / 1) = ((90 : ℝ) : WithTop ℝ) := by
  have hopt : OPT c2O 3 = ((90 : ℝ) : WithTop ℝ) := by
    refine opt_eq_of (x := (![(3, 90)] : Sel 1)) ?_ ?_ ?_ ?_
    · rw [sel, Fintype.mem_piFinset]; intro i; fin_cases i; simp [c2O, c2L]
    · simp [cost]
    · simp [dist]
    · intro y hy hyB
      rw [sel, Fintype.mem_piFinset] at hy
      have h0 := hy 0
      simp [c2O, c2L] at h0
      rcases h0 with h0 | h0 | h0 <;> simp [cost, dist, h0] at hyB ⊢ <;> norm_num
  have hmin : ∀ i, minCost (c2O i) = (c2H i 0).1 := fun i => hull_minCost c2_hull
  have hC0 : C0 c2O = 2 := by simp [C0, hmin, c2H, lv, c2h]
  refine ⟨hopt, ⟨?_, ?_, ?_⟩, ?_, c2_not_convex, ?_, ?_, ?_⟩
  · simp [stC, cost, stateSel, posOf, c2H, lv, c2h]
  · simp [stD, dist, stateSel, posOf, c2H, lv, c2h]
  · simp [stC, cost, stateSel, c2H, lv, c2h, posOf, c2lyr]
  · have hl : lamNext c2H c2lyr 1 0 = 20 := by
      unfold lamNext stepSl
      simp [posOf, c2H, c2lyr]
      exact c2_slope
    unfold dualL
    rw [hl]
    simp [stC, stD, cost, dist, stateSel, posOf, c2H, lv, c2h]
    norm_num
  · have := chain_dp_exact (O := c2O) (u := fun _ => 1) (R := 1) (B := 3) ?_ ?_ ?_ ?_
      (by omega) (by omega)
    · rw [this, hopt]
    · intro i; simp [c2O, c2L]
    · intro t ht; norm_num
    · intro t ht; simp
    · intro i q hq; simp
  · rw [(granularity_exact (G := 1) le_rfl c2O (fun i p hp => one_dvd _) 3).1, hopt]
  · rw [(granularity_exact (G := 1) le_rfl c2O (fun i p hp => one_dvd _) 3).2, hopt]

/-! ### C3: unbounded relative gap -/

def c3A : List (ℕ × ℝ) := [(1, 2), (2, 1)]
def c3B (M : ℕ) : List (ℕ × ℝ) := [(M, (M : ℝ)), (2 * M, 1)]
def c3O (M : ℕ) : Fin 2 → Finset (ℕ × ℝ) := ![c3A.toFinset, (c3B M).toFinset]
def c3H (M : ℕ) : Fin 2 → ℕ → ℕ × ℝ := ![lv c3A, lv (c3B M)]
def c3n : Fin 2 → ℕ := ![1, 1]
def c3lyr : ℕ → Fin 2 := fun k => [0, 1].getD k 0

lemma c3_hull {M : ℕ} (hM : 2 ≤ M) : ∀ i, IsHull (c3O M i) (c3n i) (c3H M i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show IsHull c3A.toFinset 1 (lv c3A)
    refine isHull_of_list c3A (by simp [c3A]) ?_ ?_ ?_
    · intro j hj; interval_cases j; norm_num [lv, c3A]
    · intro j hj; interval_cases j; norm_num [lv, c3A]
    · intro e e' hee he'; interval_cases e'; interval_cases e; exact le_rfl
  · show IsHull (c3B M).toFinset 1 (lv (c3B M))
    refine isHull_of_list (c3B M) (by simp [c3B]) ?_ ?_ ?_
    · intro j hj; interval_cases j; simp [lv, c3B]; omega
    · intro j hj; interval_cases j
      simp [lv, c3B]
      exact_mod_cast hM
    · intro e e' hee he'; interval_cases e'; interval_cases e; exact le_rfl

lemma c3_steps {M : ℕ} (hM : 2 ≤ M) :
    stepSl (c3H M) c3lyr 0 = 1 ∧ stepSl (c3H M) c3lyr 1 = ((M : ℝ) - 1) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have : posOf c3lyr 0 (c3lyr 0) = 0 := by decide
    have h2 : c3lyr 0 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c3H, lv, c3A]
  · have : posOf c3lyr 1 (c3lyr 1) = 0 := by decide
    have h2 : c3lyr 1 = 1 := by decide
    unfold stepSl; rw [this, h2]
    simp [slope, c3H, lv, c3B]
    have : (2 : ℝ) * M - M = M := by ring
    rw [this]

lemma c3_chain {M : ℕ} (hM : 2 ≤ M) : IsChain c3n (c3H M) 2 c3lyr := by
  obtain ⟨e0, e1⟩ := c3_steps hM
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have : k = 0 := by omega
    subst this
    rw [e0, e1]
    rw [div_le_one (by linarith)]; linarith
  · intro i; fin_cases i <;> decide

/-- **C3 (relative gap unbounded).** Layers `[(1,2),(2,1)]` and `[(M,M),(2M,1)]` (`M ≥ 2`),
`B = 2M + 1`: `OPT = 3`, the hull-greedy prefix (state 1, cost `M + 2`) has `D = M + 1`, and
greedy-skip `= M + 1`; hence the ratio of the best feasible value found to `OPT` is `(M+1)/3`,
unbounded in `M`. -/
theorem counterexample_C3 {M : ℕ} (hM : 2 ≤ M) :
    OPT (c3O M) (2 * M + 1) = ((3 : ℝ) : WithTop ℝ) ∧
    (stC (c3H M) c3lyr 1 = M + 2 ∧ stD (c3H M) c3lyr 1 = (M : ℝ) + 1 ∧
      stC (c3H M) c3lyr 2 = 2 * M + 2) ∧
    skipValue (c3H M) c3lyr 2 (2 * M + 1) = (M : ℝ) + 1 := by
  have p10 : posOf c3lyr 1 0 = 1 := by decide
  have p11 : posOf c3lyr 1 1 = 0 := by decide
  have p20 : posOf c3lyr 2 0 = 1 := by decide
  have p21 : posOf c3lyr 2 1 = 1 := by decide
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine opt_eq_of (x := (![(1, 2), (2 * M, 1)] : Sel 2)) ?_ ?_ ?_ ?_
    · rw [sel, Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [c3O, c3A, c3B]
    · simp [cost, Fin.sum_univ_two]; omega
    · simp [dist, Fin.sum_univ_two]; norm_num
    · intro y hy hyB
      rw [sel, Fintype.mem_piFinset] at hy
      have h0 := hy 0
      have h1 := hy 1
      simp [c3O, c3A, c3B] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp [cost, dist, Fin.sum_univ_two, h0, h1] at hyB ⊢ <;> first | omega | linarith
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p10, p11, c3H, lv, c3A, c3B]; omega
  · simp [stD, dist, stateSel, Fin.sum_univ_two, p10, p11, c3H, lv, c3A, c3B]; ring
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p20, p21, c3H, lv, c3A, c3B]; omega
  · have s0 : skipRun (c3H M) c3lyr (2 * M + 1) 0 = ⟨1 + M, ∅, fun _ => 0⟩ := by
      simp [skipRun, Fin.sum_univ_two, c3H, lv, c3A, c3B]
    have s1 : skipRun (c3H M) c3lyr (2 * M + 1) 1 =
        ⟨M + 2, ∅, Function.update (fun _ => 0) 0 1⟩ := by
      rw [skipRun, s0]
      simp [c3lyr, c3H, lv, c3A, show 1 + M ≤ 2 * M by omega]
      omega
    have s2 : skipRun (c3H M) c3lyr (2 * M + 1) 2 =
        ⟨M + 2, {1}, Function.update (fun _ => 0) 0 1⟩ := by
      rw [skipRun, s1]
      simp [c3lyr, c3H, lv, c3B]
      omega
    unfold skipValue
    rw [s2]
    simp [Fin.sum_univ_two, c3H, lv, c3A, c3B]
    ring

/-- **C3, unbounded ratio.** For every bound `K` there is `M ≥ 2` with `OPT = 3` while the
greedy-skip (and the hull-greedy prefix) value `M + 1` exceeds `K * OPT`. -/
theorem counterexample_C3_unbounded (K : ℝ) :
    ∃ M : ℕ, 2 ≤ M ∧ OPT (c3O M) (2 * M + 1) = ((3 : ℝ) : WithTop ℝ) ∧
      skipValue (c3H M) c3lyr 2 (2 * M + 1) = (M : ℝ) + 1 ∧ K * 3 < (M : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K * 3)
  refine ⟨N + 2, by omega, (counterexample_C3 (by omega)).1, (counterexample_C3 (by omega)).2.2, ?_⟩
  push_cast
  linarith

/-! ### C4: non-contiguous bit sets with equal sizes -/

def c4A : List (ℕ × ℝ) := [(2, 11), (3, 1), (4, 0)]
def c4B : List (ℕ × ℝ) := [(2, 36), (4, 20), (8, 0)]
def c4O : Fin 2 → Finset (ℕ × ℝ) := ![c4A.toFinset, c4B.toFinset]
def c4H : Fin 2 → ℕ → ℕ × ℝ := ![lv c4A, lv c4B]
def c4n : Fin 2 → ℕ := ![2, 2]
def c4lyr : ℕ → Fin 2 := fun k => [0, 1, 1, 0].getD k 0

lemma c4_hull : ∀ i, IsHull (c4O i) (c4n i) (c4H i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show IsHull c4A.toFinset 2 (lv c4A)
    refine isHull_of_list c4A (by simp [c4A]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, c4A]
    · intro j hj; interval_cases j <;> norm_num [lv, c4A]
    · intro e e' hee he'
      interval_cases e' <;> interval_cases e <;> norm_num [slope, lv, c4A]
  · show IsHull c4B.toFinset 2 (lv c4B)
    refine isHull_of_list c4B (by simp [c4B]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, c4B]
    · intro j hj; interval_cases j <;> norm_num [lv, c4B]
    · intro e e' hee he'
      interval_cases e' <;> interval_cases e <;> norm_num [slope, lv, c4B]

lemma c4_steps : stepSl c4H c4lyr 0 = 10 ∧ stepSl c4H c4lyr 1 = 8 ∧ stepSl c4H c4lyr 2 = 5 ∧
    stepSl c4H c4lyr 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : posOf c4lyr 0 (c4lyr 0) = 0 := by decide
    have h2 : c4lyr 0 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c4H, lv, c4A]
  · have : posOf c4lyr 1 (c4lyr 1) = 0 := by decide
    have h2 : c4lyr 1 = 1 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c4H, lv, c4B]
  · have : posOf c4lyr 2 (c4lyr 2) = 1 := by decide
    have h2 : c4lyr 2 = 1 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c4H, lv, c4B]
  · have : posOf c4lyr 3 (c4lyr 3) = 1 := by decide
    have h2 : c4lyr 3 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, c4H, lv, c4A]

lemma c4_chain : IsChain c4n c4H 4 c4lyr := by
  obtain ⟨e0, e1, e2, e3⟩ := c4_steps
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have hk3 : k < 3 := by omega
    interval_cases k <;> simp [e0, e1, e2, e3] <;> norm_num
  · intro i; fin_cases i <;> decide

/-- **C4 (non-contiguous bit sets, equal sizes).** Layers `[(2,11),(3,1),(4,0)]` and
`[(2,36),(4,20),(8,0)]`, `B = 6`: `OPT = 31`, the hull-greedy prefix (state 1, cost 5) has
`D = 37`, greedy-skip `36`, dual bound `29`. Convexity holds, but the cost steps differ, so T4
does not apply. -/
theorem counterexample_C4 :
    OPT c4O 6 = ((31 : ℝ) : WithTop ℝ) ∧
    (stC c4H c4lyr 1 = 5 ∧ stD c4H c4lyr 1 = 37 ∧ stC c4H c4lyr 2 = 7) ∧
    skipValue c4H c4lyr 4 6 = 36 ∧ dualL c4H c4lyr 4 1 6 = 29 := by
  have p10 : posOf c4lyr 1 0 = 1 := by decide
  have p11 : posOf c4lyr 1 1 = 0 := by decide
  have p20 : posOf c4lyr 2 0 = 1 := by decide
  have p21 : posOf c4lyr 2 1 = 1 := by decide
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine opt_eq_of (x := (![(2, 11), (4, 20)] : Sel 2)) ?_ ?_ ?_ ?_
    · rw [sel, Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [c4O, c4A, c4B]
    · simp [cost, Fin.sum_univ_two]
    · simp [dist, Fin.sum_univ_two]; norm_num
    · intro y hy hyB
      rw [sel, Fintype.mem_piFinset] at hy
      have h0 := hy 0
      have h1 := hy 1
      simp [c4O, c4A, c4B] at h0 h1
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        simp [cost, dist, Fin.sum_univ_two, h0, h1] at hyB ⊢ <;> norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p10, p11, c4H, lv, c4A, c4B]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, p10, p11, c4H, lv, c4A, c4B]; norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p20, p21, c4H, lv, c4A, c4B]
  · simp [skipValue, skipRun, c4H, c4lyr, lv, c4A, c4B, Fin.sum_univ_two]
  · obtain ⟨-, e1, -⟩ := c4_steps
    unfold dualL lamNext
    have hl : (if 1 < 4 then stepSl c4H c4lyr 1 else 0) = 8 := by simp [e1]
    rw [hl]
    simp [stC, stD, cost, dist, stateSel, Fin.sum_univ_two, p10, p11, c4H, lv, c4A, c4B]
    norm_num

/-! ### The collinear hull point (T4: collinear points must be kept) -/

def wA : List (ℕ × ℝ) := [(1, 6), (2, 4), (3, 2)]
def wB : List (ℕ × ℝ) := [(1, 5), (2, 4)]
def wdA : List (ℕ × ℝ) := [(1, 6), (3, 2)]
def wO : Fin 2 → Finset (ℕ × ℝ) := ![wA.toFinset, wB.toFinset]
def wH : Fin 2 → ℕ → ℕ × ℝ := ![lv wA, lv wB]
def wn : Fin 2 → ℕ := ![2, 1]
def wlyr : ℕ → Fin 2 := fun k => [0, 0, 1].getD k 0
/-- The instance whose layer 0 has lost its collinear point, with its hull. -/
def wO' : Fin 2 → Finset (ℕ × ℝ) := ![wdA.toFinset, wB.toFinset]
def wH' : Fin 2 → ℕ → ℕ × ℝ := ![lv wdA, lv wB]
def wn' : Fin 2 → ℕ := ![1, 1]
def wlyr' : ℕ → Fin 2 := fun k => [0, 1].getD k 0

lemma w_hull : ∀ i, IsHull (wO i) (wn i) (wH i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show IsHull wA.toFinset 2 (lv wA)
    refine isHull_of_list wA (by simp [wA]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, wA]
    · intro j hj; interval_cases j <;> norm_num [lv, wA]
    · intro e e' hee he'
      interval_cases e' <;> interval_cases e <;> norm_num [slope, lv, wA]
  · show IsHull wB.toFinset 1 (lv wB)
    refine isHull_of_list wB (by simp [wB]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, wB]
    · intro j hj; interval_cases j <;> norm_num [lv, wB]
    · intro e e' hee he'; interval_cases e'; interval_cases e; exact le_rfl

lemma w_hull' : ∀ i, IsHull (wO' i) (wn' i) (wH' i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show IsHull wdA.toFinset 1 (lv wdA)
    refine isHull_of_list wdA (by simp [wdA]) ?_ ?_ ?_
    · intro j hj; interval_cases j; norm_num [lv, wdA]
    · intro j hj; interval_cases j; norm_num [lv, wdA]
    · intro e e' hee he'; interval_cases e'; interval_cases e; exact le_rfl
  · show IsHull wB.toFinset 1 (lv wB)
    refine isHull_of_list wB (by simp [wB]) ?_ ?_ ?_
    · intro j hj; interval_cases j <;> norm_num [lv, wB]
    · intro j hj; interval_cases j <;> norm_num [lv, wB]
    · intro e e' hee he'; interval_cases e'; interval_cases e; exact le_rfl

lemma w_steps : stepSl wH wlyr 0 = 2 ∧ stepSl wH wlyr 1 = 2 ∧ stepSl wH wlyr 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : posOf wlyr 0 (wlyr 0) = 0 := by decide
    have h2 : wlyr 0 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, wH, lv, wA]
  · have : posOf wlyr 1 (wlyr 1) = 1 := by decide
    have h2 : wlyr 1 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, wH, lv, wA]
  · have : posOf wlyr 2 (wlyr 2) = 0 := by decide
    have h2 : wlyr 2 = 1 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, wH, lv, wB]

lemma w_chain : IsChain wn wH 3 wlyr := by
  obtain ⟨e0, e1, e2⟩ := w_steps
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have hk3 : k < 2 := by omega
    interval_cases k <;> simp [e0, e1, e2] <;> norm_num
  · intro i; fin_cases i <;> decide

lemma w_steps' : stepSl wH' wlyr' 0 = 2 ∧ stepSl wH' wlyr' 1 = 1 := by
  refine ⟨?_, ?_⟩
  · have : posOf wlyr' 0 (wlyr' 0) = 0 := by decide
    have h2 : wlyr' 0 = 0 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, wH', lv, wdA]
  · have : posOf wlyr' 1 (wlyr' 1) = 0 := by decide
    have h2 : wlyr' 1 = 1 := by decide
    unfold stepSl; rw [this, h2]; norm_num [slope, wH', lv, wB]

lemma w_chain' : IsChain wn' wH' 2 wlyr' := by
  obtain ⟨e0, e1⟩ := w_steps'
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have : k = 0 := by omega
    subst this; simp [e0, e1]
  · intro i; fin_cases i <;> decide

/-- The vertex list without the collinear point `(2,4)` is not a hull of the layer
`[(1,6),(2,4),(3,2)]`: the pruned point `(2,4)` minimises `d + 2c` but is not a vertex. -/
lemma w_dropped_not_hull : ¬ IsHull wA.toFinset 1 (lv wdA) := by
  intro h
  have hpr : IsPruned wA.toFinset (2, 4) := by
    refine ⟨by simp [wA], fun q' hq' hle => ?_⟩
    simp [wA] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact absurd hle (by norm_num [Prod.le_def])
    · rfl
    · exact absurd hle (by norm_num [Prod.le_def])
  obtain ⟨j, hj, hjq⟩ := h.complete (2, 4) hpr ⟨2, by norm_num, fun q' hq' => by
    simp [wA] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num⟩
  interval_cases j <;> simp [lv, wdA] at hjq

/-- **Collinear hull point.** Layers `[(1,6),(2,4),(3,2)]` and `[(1,5),(2,4)]`, `B = 3`:
`OPT = 9`. With collinear points kept the hull-greedy prefix (state 1, cost 3) has `D = 9 = OPT`
(T4 applies: both layers convex with unit steps). A hull that drops the collinear option `(2,4)`
(layer `[(1,6),(3,2)]`, hull greedy with states `(2, 11)`, `(4, 7)`) returns `D = 11 > 9`, so
it loses the optimal selection; and that shortened vertex list is not a hull of the original
layer. -/
theorem counterexample_collinear :
    OPT wO 3 = ((9 : ℝ) : WithTop ℝ) ∧
    (stC wH wlyr 1 = 3 ∧ stD wH wlyr 1 = 9 ∧ stC wH wlyr 2 = 4) ∧
    (stC wH' wlyr' 0 = 2 ∧ stD wH' wlyr' 0 = 11 ∧ stC wH' wlyr' 1 = 4 ∧ (9 : ℝ) < 11) ∧
    ¬ IsHull (wO 0) 1 (lv wdA) := by
  have p10 : posOf wlyr 1 0 = 1 := by decide
  have p11 : posOf wlyr 1 1 = 0 := by decide
  have p20 : posOf wlyr 2 0 = 2 := by decide
  have p21 : posOf wlyr 2 1 = 0 := by decide
  have q00 : posOf wlyr' 0 0 = 0 := by decide
  have q01 : posOf wlyr' 0 1 = 0 := by decide
  have q10 : posOf wlyr' 1 0 = 1 := by decide
  have q11 : posOf wlyr' 1 1 = 0 := by decide
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, by norm_num⟩, w_dropped_not_hull⟩
  · refine opt_eq_of (x := (![(2, 4), (1, 5)] : Sel 2)) ?_ ?_ ?_ ?_
    · rw [sel, Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [wO, wA, wB]
    · simp [cost, Fin.sum_univ_two]
    · simp [dist, Fin.sum_univ_two]; norm_num
    · intro y hy hyB
      rw [sel, Fintype.mem_piFinset] at hy
      have h0 := hy 0
      have h1 := hy 1
      simp [wO, wA, wB] at h0 h1
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp [cost, dist, Fin.sum_univ_two, h0, h1] at hyB ⊢ <;> norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p10, p11, wH, lv, wA, wB]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, p10, p11, wH, lv, wA, wB]; norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, p20, p21, wH, lv, wA, wB]
  · simp [stC, cost, stateSel, Fin.sum_univ_two, q00, q01, wH', lv, wdA, wB]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, q00, q01, wH', lv, wdA, wB]; norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, q10, q11, wH', lv, wdA, wB]

end Examples


/-! ## T6 (few size classes) -/

section T6

variable {m s : ℕ} (c0 : Fin m → ℕ) (d0 : Fin m → ℝ) (n : Fin m → ℕ) (g : Fin m → ℕ → ℝ)
  (cl : Fin m → Fin s) (U : Fin s → ℕ)

/-- Option `j` of layer `i`: cost `c_i0 + j u_i` (contiguous equal steps of cost `u_i = U (cl i)`),
distortion `d_i0` minus the first `j` drops. -/
noncomputable def uOpt (i : Fin m) (j : ℕ) : ℕ × ℝ :=
  (c0 i + j * U (cl i), d0 i - ∑ l ∈ range j, g i l)

/-- The layer with options `0, ..., n_i`. -/
noncomputable def uO (i : Fin m) : Finset (ℕ × ℝ) := (range (n i + 1)).image (uOpt c0 d0 g cl U i)

/-- The layers of class `c`. -/
def cls (c : Fin s) : Finset (Fin m) := univ.filter fun i => cl i = c

/-- Number of increments available in class `c`. -/
def Ncls (c : Fin s) : ℕ := ∑ i ∈ cls cl c, n i

/-- Subsets of drops (positions `S i ⊆ {0..n_i-1}` in each layer). -/
def dropFamily : Finset (Fin m → Finset ℕ) := Fintype.piFinset fun i => (range (n i)).powerset

/-- The total of the drops `S` within class `c`. -/
def dropSum (c : Fin s) (S : Fin m → Finset ℕ) : ℝ := ∑ i ∈ cls cl c, ∑ l ∈ S i, g i l

/-- Sum of the `t` largest drops over all layers of class `c`: the maximum total of `t` drops of
the class (`t ≤ N_c`). -/
noncomputable def topSum (c : Fin s) (t : ℕ) : ℝ :=
  sSup (((dropFamily n).filter fun S => ∑ i ∈ cls cl c, (S i).card = t).image
    (dropSum g cl c) : Set ℝ)

variable {c0 d0 n g cl U}

lemma exists_alloc (I : Finset (Fin m)) : ∀ t, t ≤ ∑ i ∈ I, n i →
    ∃ j : Fin m → ℕ, (∀ i ∈ I, j i ≤ n i) ∧ ∑ i ∈ I, j i = t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨fun _ => 0, fun _ _ => Nat.zero_le _, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨j, hj, hs⟩ := ih (by omega)
    have : ∃ i ∈ I, j i < n i := by
      by_contra h
      push Not at h
      have : ∑ i ∈ I, n i ≤ ∑ i ∈ I, j i := Finset.sum_le_sum h
      omega
    obtain ⟨i, hi, hji⟩ := this
    refine ⟨Function.update j i (j i + 1), fun k hk => ?_, ?_⟩
    · by_cases h : k = i
      · subst h; simpa using hji
      · simpa [Function.update_of_ne h] using hj k hk
    · have := Finset.sum_update_of_mem hi j (j i + 1)
      rw [this]
      have h2 := Finset.add_sum_erase I j hi
      have h3 : ∑ x ∈ I \ {i}, j x = ∑ x ∈ I.erase i, j x := by
        rw [Finset.sdiff_singleton_eq_erase]
      omega

/-- Exchange argument: any family of drops is dominated by a prefix allocation of the same
size, because within a layer the drops are non-increasing. -/
lemma exists_prefix (hanti : ∀ i l l', l ≤ l' → l' < n i → g i l' ≤ g i l)
    (I : Finset (Fin m)) (S : Fin m → Finset ℕ) (hS : S ∈ dropFamily n) :
    ∃ j : Fin m → ℕ, (∀ i ∈ I, j i ≤ n i) ∧ ∑ i ∈ I, j i = ∑ i ∈ I, (S i).card ∧
      ∑ i ∈ I, ∑ l ∈ S i, g i l ≤ ∑ i ∈ I, ∑ l ∈ range (j i), g i l := by
  classical
  let good : Finset (Fin m → Finset ℕ) := (dropFamily n).filter fun S' =>
    ∑ i ∈ I, (S' i).card = ∑ i ∈ I, (S i).card ∧
      ∑ i ∈ I, ∑ l ∈ S i, g i l ≤ ∑ i ∈ I, ∑ l ∈ S' i, g i l
  have hgood : good.Nonempty := ⟨S, Finset.mem_filter.2 ⟨hS, rfl, le_rfl⟩⟩
  obtain ⟨S', hS'mem, hmin⟩ := Finset.exists_min_image good (fun S' => ∑ i ∈ I, ∑ l ∈ S' i, l)
    hgood
  have hmem := Finset.mem_filter.1 hS'mem
  obtain ⟨hS'fam, hcard, hsum⟩ := hmem
  have hsub : ∀ i, S' i ⊆ range (n i) := by
    have := hS'fam
    unfold dropFamily at this
    rw [Fintype.mem_piFinset] at this
    exact fun i => Finset.mem_powerset.1 (this i)
  -- prefix closure
  have hclosed : ∀ i ∈ I, ∀ l ∈ S' i, ∀ l' < l, l' ∈ S' i := by
    intro i hi l hl l' hl'
    by_contra hnot
    have hln : l < n i := Finset.mem_range.1 (hsub i hl)
    let T : Fin m → Finset ℕ := Function.update S' i (insert l' ((S' i).erase l))
    have hTfam : T ∈ dropFamily n := by
      unfold dropFamily; rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [T, Function.update_self, Finset.mem_powerset]
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_range.2 (by omega)
        · exact hsub _ (Finset.mem_of_mem_erase hx)
      · simp only [T, Function.update_of_ne hk, Finset.mem_powerset]; exact hsub k
    have hTi : (T i) = insert l' ((S' i).erase l) := by simp [T]
    have hcT : (T i).card = (S' i).card := by
      rw [hTi, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hl]
      have : 0 < (S' i).card := Finset.card_pos.2 ⟨l, hl⟩
      omega
    have hsT : ∑ x ∈ T i, g i x ≥ ∑ x ∈ S' i, g i x := by
      rw [hTi, Finset.sum_insert (fun h => hnot (Finset.mem_of_mem_erase h)),
        ← Finset.add_sum_erase (S' i) _ hl]
      have := hanti i l' l hl'.le hln
      linarith
    have hpT : ∑ x ∈ T i, x + l = ∑ x ∈ S' i, x + l' := by
      rw [hTi, Finset.sum_insert (fun h => hnot (Finset.mem_of_mem_erase h)),
        ← Finset.add_sum_erase (S' i) (fun x => x) hl]
      omega
    have hcardT : ∑ k ∈ I, (T k).card = ∑ k ∈ I, (S' k).card := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k = i
      · subst h; exact hcT
      · simp [T, Function.update_of_ne h]
    have hsumT : ∑ k ∈ I, ∑ x ∈ S' k, g k x ≤ ∑ k ∈ I, ∑ x ∈ T k, g k x := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : k = i
      · subst h; exact hsT
      · simp [T, Function.update_of_ne h]
    have hpotT : ∑ k ∈ I, ∑ x ∈ T k, x + l = ∑ k ∈ I, ∑ x ∈ S' k, x + l' := by
      have e1 := Finset.add_sum_erase I (fun k => ∑ x ∈ T k, x) hi
      have e2 := Finset.add_sum_erase I (fun k => ∑ x ∈ S' k, x) hi
      have e3 : ∑ k ∈ I.erase i, ∑ x ∈ T k, x = ∑ k ∈ I.erase i, ∑ x ∈ S' k, x :=
        Finset.sum_congr rfl fun k hk => by simp [T, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      omega
    have hTgood : T ∈ good := Finset.mem_filter.2 ⟨hTfam, hcardT.trans hcard,
      hsum.trans hsumT⟩
    have := hmin T hTgood
    omega
  -- hence `S' i = range (card)`
  have hrange : ∀ i ∈ I, S' i = range (S' i).card := by
    intro i hi
    have hsubr : S' i ⊆ range (S' i).card := by
      intro l hl
      rw [Finset.mem_range]
      have : range (l + 1) ⊆ S' i := by
        intro x hx
        rw [Finset.mem_range] at hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
        · exact hclosed i hi l hl x h
        · rw [h]; exact hl
      have := Finset.card_le_card this
      simp at this
      omega
    exact Finset.eq_of_subset_of_card_le hsubr (by simp)
  refine ⟨fun i => (S' i).card, fun i hi => ?_, hcard, ?_⟩
  · calc (S' i).card ≤ (range (n i)).card := Finset.card_le_card (hsub i)
      _ = n i := by simp
  · refine hsum.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hrange i hi]

end T6


section T6b

variable {m s : ℕ} {c0 : Fin m → ℕ} {d0 : Fin m → ℝ} {n : Fin m → ℕ} {g : Fin m → ℕ → ℝ}
  {cl : Fin m → Fin s} {U : Fin s → ℕ}

/-- Drops of the class `c` with `t` of them chosen. -/
def Fam (n : Fin m → ℕ) (cl : Fin m → Fin s) (c : Fin s) (t : ℕ) : Finset (Fin m → Finset ℕ) :=
  (dropFamily n).filter fun S => ∑ i ∈ cls cl c, (S i).card = t

/-- The prefix family of an allocation `j`. -/
def prefixSel (n : Fin m → ℕ) (j : Fin m → ℕ) : Fin m → Finset ℕ := fun i => range (min (j i) (n i))

lemma prefixSel_mem (j : Fin m → ℕ) : prefixSel n j ∈ dropFamily n := by
  unfold dropFamily prefixSel
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_powerset]
  exact Finset.range_subset_range.2 (min_le_right _ _)

lemma fam_nonempty {c : Fin s} {t : ℕ} (ht : t ≤ Ncls n cl c) : (Fam n cl c t).Nonempty := by
  obtain ⟨j, hj, hs⟩ := exists_alloc (cls cl c) t ht
  refine ⟨prefixSel n j, Finset.mem_filter.2 ⟨prefixSel_mem j, ?_⟩⟩
  rw [← hs]
  apply Finset.sum_congr rfl
  intro i hi
  simp [prefixSel, min_eq_left (hj i hi)]

lemma topSum_mem {c : Fin s} {t : ℕ} (ht : t ≤ Ncls n cl c) :
    ∃ S ∈ Fam n cl c t, dropSum g cl c S = topSum n g cl c t := by
  have hne := (fam_nonempty ht).image (dropSum g cl c)
  have := Finset.Nonempty.csSup_mem hne
  unfold topSum
  obtain ⟨S, hS, hSe⟩ := Finset.mem_image.1 this
  exact ⟨S, hS, hSe⟩

lemma le_topSum {c : Fin s} {t : ℕ} {S : Fin m → Finset ℕ} (hS : S ∈ Fam n cl c t) :
    dropSum g cl c S ≤ topSum n g cl c t := by
  unfold topSum
  exact le_csSup (Finset.bddAbove _) (by
    rw [Finset.mem_coe]; exact Finset.mem_image_of_mem _ hS)

/-- Prefix allocations are bounded by the top sum. -/
lemma sum_prefix_le_topSum {c : Fin s} (j : Fin m → ℕ) (hj : ∀ i ∈ cls cl c, j i ≤ n i) :
    ∑ i ∈ cls cl c, ∑ l ∈ range (j i), g i l ≤ topSum n g cl c (∑ i ∈ cls cl c, j i) := by
  have hS : prefixSel n j ∈ Fam n cl c (∑ i ∈ cls cl c, j i) := by
    refine Finset.mem_filter.2 ⟨prefixSel_mem j, ?_⟩
    apply Finset.sum_congr rfl
    intro i hi
    simp [prefixSel, min_eq_left (hj i hi)]
  have := le_topSum (g := g) hS
  refine le_trans (le_of_eq ?_) this
  unfold dropSum
  apply Finset.sum_congr rfl
  intro i hi
  simp [prefixSel, min_eq_left (hj i hi)]

/-- The top sum is attained by a prefix allocation. -/
lemma exists_prefix_attain (hanti : ∀ i l l', l ≤ l' → l' < n i → g i l' ≤ g i l) {c : Fin s}
    {t : ℕ} (ht : t ≤ Ncls n cl c) :
    ∃ j : Fin m → ℕ, (∀ i ∈ cls cl c, j i ≤ n i) ∧ ∑ i ∈ cls cl c, j i = t ∧
      ∑ i ∈ cls cl c, ∑ l ∈ range (j i), g i l = topSum n g cl c t := by
  obtain ⟨S, hS, hSe⟩ := topSum_mem (g := g) ht
  have hSm := (Finset.mem_filter.1 hS)
  obtain ⟨j, hj, hjs, hjv⟩ := exists_prefix hanti (cls cl c) S hSm.1
  have hjt : ∑ i ∈ cls cl c, j i = t := by rw [hjs]; exact hSm.2
  refine ⟨j, hj, hjt, le_antisymm ?_ ?_⟩
  · have := sum_prefix_le_topSum (g := g) (cl := cl) (c := c) j hj
    rwa [hjt] at this
  · rw [← hSe]; exact hjv

lemma topSum_succ_le (hg0 : ∀ i l, l < n i → 0 < g i l) {c : Fin s} {t : ℕ}
    (ht : t < Ncls n cl c) : topSum n g cl c t ≤ topSum n g cl c (t + 1) := by
  obtain ⟨S, hS, hSe⟩ := topSum_mem (g := g) (c := c) (t := t) ht.le
  have hSm := Finset.mem_filter.1 hS
  have hfam := hSm.1
  unfold dropFamily at hfam
  rw [Fintype.mem_piFinset] at hfam
  have : ∃ i ∈ cls cl c, (S i).card < n i := by
    by_contra h
    push Not at h
    have h1 : ∑ i ∈ cls cl c, n i ≤ ∑ i ∈ cls cl c, (S i).card := Finset.sum_le_sum h
    have h2 := hSm.2
    have h3 : t < ∑ i ∈ cls cl c, n i := ht
    omega
  obtain ⟨i, hi, hcard⟩ := this
  have : ∃ l, l < n i ∧ l ∉ S i := by
    by_contra h
    push Not at h
    have : range (n i) ⊆ S i := fun l hl => h l (Finset.mem_range.1 hl)
    have := Finset.card_le_card this
    simp at this
    omega
  obtain ⟨l, hl, hlS⟩ := this
  let S' : Fin m → Finset ℕ := Function.update S i (insert l (S i))
  have hS'fam : S' ∈ dropFamily n := by
    unfold dropFamily; rw [Fintype.mem_piFinset]
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [S', Function.update_self, Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_range.2 hl
      · exact Finset.mem_powerset.1 (hfam k) hx
    · simp only [S', Function.update_of_ne hk]; exact hfam k
  have hcardS' : ∑ k ∈ cls cl c, (S' k).card = t + 1 := by
    have e1 := Finset.add_sum_erase (cls cl c) (fun k => (S' k).card) hi
    have e2 := Finset.add_sum_erase (cls cl c) (fun k => (S k).card) hi
    have e3 : ∑ k ∈ (cls cl c).erase i, (S' k).card = ∑ k ∈ (cls cl c).erase i, (S k).card :=
      Finset.sum_congr rfl fun k hk => by simp [S', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have e4 : (S' i).card = (S i).card + 1 := by
      simp [S', Finset.card_insert_of_notMem hlS]
    have := hSm.2
    omega
  have hmem : S' ∈ Fam n cl c (t + 1) := Finset.mem_filter.2 ⟨hS'fam, hcardS'⟩
  have hdrop : dropSum g cl c S' = dropSum g cl c S + g i l := by
    unfold dropSum
    have e1 := Finset.add_sum_erase (cls cl c) (fun k => ∑ x ∈ S' k, g k x) hi
    have e2 := Finset.add_sum_erase (cls cl c) (fun k => ∑ x ∈ S k, g k x) hi
    have e3 : ∑ k ∈ (cls cl c).erase i, ∑ x ∈ S' k, g k x = ∑ k ∈ (cls cl c).erase i, ∑ x ∈ S k, g k x :=
      Finset.sum_congr rfl fun k hk => by simp [S', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have e4 : ∑ x ∈ S' i, g i x = ∑ x ∈ S i, g i x + g i l := by
      simp [S', Finset.sum_insert hlS, add_comm]
    linarith
  have := le_topSum (g := g) hmem
  have hpos := hg0 i l hl
  rw [hdrop] at this
  linarith

lemma topSum_mono (hg0 : ∀ i l, l < n i → 0 < g i l) {c : Fin s} {t t' : ℕ} (h : t ≤ t')
    (ht' : t' ≤ Ncls n cl c) : topSum n g cl c t ≤ topSum n g cl c t' := by
  induction h with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i b
    exact (ih (by omega)).trans (topSum_succ_le hg0 (by omega))

end T6b


section T6c

variable {m s : ℕ} {c0 : Fin m → ℕ} {d0 : Fin m → ℝ} {n : Fin m → ℕ} {g : Fin m → ℕ → ℝ}
  {cl : Fin m → Fin s} {U : Fin s → ℕ}

lemma sum_fiber_nat (f : Fin m → ℕ) : ∑ i, f i = ∑ c : Fin s, ∑ i ∈ cls cl c, f i :=
  (Finset.sum_fiberwise univ cl f).symm

lemma sum_fiber_real (f : Fin m → ℝ) : ∑ i, f i = ∑ c : Fin s, ∑ i ∈ cls cl c, f i :=
  (Finset.sum_fiberwise univ cl f).symm

lemma uOpt_mem (i : Fin m) {j : ℕ} (hj : j ≤ n i) : uOpt c0 d0 g cl U i j ∈ uO c0 d0 n g cl U i :=
  Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩

lemma cost_uOpt (j : Fin m → ℕ) :
    cost (fun i => uOpt c0 d0 g cl U i (j i)) =
      ∑ i, c0 i + ∑ c : Fin s, (∑ i ∈ cls cl c, j i) * U c := by
  unfold cost uOpt
  simp only
  rw [Finset.sum_add_distrib]
  congr 1
  rw [sum_fiber_nat (cl := cl) (fun i => j i * U (cl i))]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have : cl i = c := (Finset.mem_filter.1 hi).2
  rw [this]

lemma dist_uOpt (j : Fin m → ℕ) :
    dist (fun i => uOpt c0 d0 g cl U i (j i)) =
      ∑ i, d0 i - ∑ c : Fin s, ∑ i ∈ cls cl c, ∑ l ∈ range (j i), g i l := by
  unfold dist uOpt
  simp only
  rw [Finset.sum_sub_distrib, sum_fiber_real (cl := cl) (fun i => ∑ l ∈ range (j i), g i l)]

/-- **T6 (few size classes).** Every layer is convex with contiguous equal steps of cost
`u_i = U (cl i)` (options `j = 0..n_i` with cost `c_i0 + j u_i` and distortion `d_i0` minus the first
`j` drops; drops positive and non-increasing); layers are grouped into classes by their step cost.
Then, for `B ≥ C0 = ∑ c_i0` and `R = B - C0`, `OPT(B)` equals the minimum over class totals
`(t_c)` with `t_c ≤ N_c` and `∑_c t_c U_c ≤ R` of `D_0 - ∑_c topSum_c(t_c)`, where `topSum_c(t)` is the
sum of the `t` largest drops over all layers of class `c` (formalised as the maximum total of `t`
drops of the class). -/
theorem few_classes_exact (hanti : ∀ i l l', l ≤ l' → l' < n i → g i l' ≤ g i l) {B : ℕ}
    (hB : ∑ i, c0 i ≤ B) :
    OPT (uO c0 d0 n g cl U) B =
      ((Fintype.piFinset fun c : Fin s => range (Ncls n cl c + 1)).filter fun t =>
          ∑ c, t c * U c ≤ B - ∑ i, c0 i).inf
        fun t => ((∑ i, d0 i - ∑ c, topSum n g cl c (t c) : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · refine Finset.le_inf fun t ht => ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ht
    obtain ⟨hbox, hfeas⟩ := ht
    have hex : ∀ c, ∃ j : Fin m → ℕ, (∀ i ∈ cls cl c, j i ≤ n i) ∧ ∑ i ∈ cls cl c, j i = t c ∧
        ∑ i ∈ cls cl c, ∑ l ∈ range (j i), g i l = topSum n g cl c (t c) := fun c =>
      exists_prefix_attain hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 (hbox c)))
    choose jc hjc1 hjc2 hjc3 using hex
    let j : Fin m → ℕ := fun i => jc (cl i) i
    have hj : ∀ i, j i ≤ n i := fun i =>
      hjc1 (cl i) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    have hjcls : ∀ c, ∀ i ∈ cls cl c, j i = jc c i := fun c i hi => by
      have : cl i = c := (Finset.mem_filter.1 hi).2
      simp [j, this]
    have hmem : (fun i => uOpt c0 d0 g cl U i (j i)) ∈ sel (uO c0 d0 n g cl U) := by
      rw [sel, Fintype.mem_piFinset]; exact fun i => uOpt_mem i (hj i)
    have hsum : ∀ c, ∑ i ∈ cls cl c, j i = t c := fun c => by
      rw [← hjc2 c]; exact Finset.sum_congr rfl fun i hi => hjcls c i hi
    have hcost := cost_uOpt (c0 := c0) (d0 := d0) (g := g) (cl := cl) (U := U) j
    simp only [hsum] at hcost
    have hc : cost (fun i => uOpt c0 d0 g cl U i (j i)) ≤ B := by omega
    have hdist := dist_uOpt (c0 := c0) (d0 := d0) (g := g) (cl := cl) (U := U) j
    have hd2 : ∀ c, ∑ i ∈ cls cl c, ∑ l ∈ range (j i), g i l = topSum n g cl c (t c) := fun c => by
      rw [← hjc3 c]; exact Finset.sum_congr rfl fun i hi => by rw [hjcls c i hi]
    simp only [hd2] at hdist
    have := OPT_le hmem hc
    rwa [hdist] at this
  · refine le_OPT_iff.2 fun y hy hyB => ?_
    rw [sel, Fintype.mem_piFinset] at hy
    have hex : ∀ i, ∃ j, j ≤ n i ∧ y i = uOpt c0 d0 g cl U i j := fun i => by
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 (hy i)
      exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hje.symm⟩
    choose j hj hyj using hex
    have hy' : y = fun i => uOpt c0 d0 g cl U i (j i) := funext hyj
    subst hy'
    let t : Fin s → ℕ := fun c => ∑ i ∈ cls cl c, j i
    have hcost := cost_uOpt (c0 := c0) (d0 := d0) (g := g) (cl := cl) (U := U) j
    have hdist := dist_uOpt (c0 := c0) (d0 := d0) (g := g) (cl := cl) (U := U) j
    have ht : t ∈ (Fintype.piFinset fun c : Fin s => range (Ncls n cl c + 1)).filter fun t =>
        ∑ c, t c * U c ≤ B - ∑ i, c0 i := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun c => Finset.mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
      · exact Finset.sum_le_sum fun i hi => hj i
      · have : cost (fun i => uOpt c0 d0 g cl U i (j i)) ≤ B := hyB
        rw [hcost] at this
        show ∑ c, (∑ i ∈ cls cl c, j i) * U c ≤ B - ∑ i, c0 i
        omega
    refine le_trans (Finset.inf_le ht) ?_
    rw [WithTop.coe_le_coe, hdist]
    have : ∑ c : Fin s, ∑ i ∈ cls cl c, ∑ l ∈ range (j i), g i l ≤ ∑ c, topSum n g cl c (t c) :=
      Finset.sum_le_sum fun c _ => sum_prefix_le_topSum j (fun i _ => hj i)
    linarith

/-- **T6, greedy last class.** For any class `c₀` with `U c₀ > 0`, restricting to class totals whose
`c₀`-coordinate is the largest feasible one, `min (N_{c₀}) ((R - ∑_{c ≠ c₀} t_c U_c) / U_{c₀})`,
loses nothing: enumerating the other classes and taking the largest feasible `t_{c₀}` is exact. -/
theorem few_classes_greedy_last (hg0 : ∀ i l, l < n i → 0 < g i l)
    (hanti : ∀ i l l', l ≤ l' → l' < n i → g i l' ≤ g i l) {B : ℕ} (hB : ∑ i, c0 i ≤ B)
    (c₀ : Fin s) (hU : 0 < U c₀) :
    OPT (uO c0 d0 n g cl U) B =
      ((Fintype.piFinset fun c : Fin s => range (Ncls n cl c + 1)).filter fun t =>
          ∑ c, t c * U c ≤ B - ∑ i, c0 i ∧
          t c₀ = min (Ncls n cl c₀)
            ((B - ∑ i, c0 i - ∑ c ∈ univ.erase c₀, t c * U c) / U c₀)).inf
        fun t => ((∑ i, d0 i - ∑ c, topSum n g cl c (t c) : ℝ) : WithTop ℝ) := by
  rw [few_classes_exact hanti hB]
  apply le_antisymm
  · -- the restricted infimum is over a subset
    apply Finset.inf_mono
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1⟩
  · refine Finset.le_inf fun t ht => ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ht
    obtain ⟨hbox, hfeas⟩ := ht
    let R := B - ∑ i, c0 i
    let rest := ∑ c ∈ univ.erase c₀, t c * U c
    let t' : Fin s → ℕ := Function.update t c₀ (min (Ncls n cl c₀) ((R - rest) / U c₀))
    have hsplit : ∑ c, t c * U c = t c₀ * U c₀ + rest := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ c₀)]
    have hsplit' : ∑ c, t' c * U c = t' c₀ * U c₀ + rest := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ c₀)]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      simp [t', Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    have hc0 : t c₀ ≤ (R - rest) / U c₀ := by
      rw [Nat.le_div_iff_mul_le hU]; omega
    have ht0 : t c₀ ≤ Ncls n cl c₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hbox c₀))
    have hle : t c₀ ≤ t' c₀ := by simp [t', le_min ht0 hc0]
    have ht'0 : t' c₀ = min (Ncls n cl c₀) ((R - rest) / U c₀) := by simp [t']
    have ht'mem : t' ∈ (Fintype.piFinset fun c : Fin s => range (Ncls n cl c + 1)).filter fun t =>
          ∑ c, t c * U c ≤ B - ∑ i, c0 i ∧
          t c₀ = min (Ncls n cl c₀) ((B - ∑ i, c0 i - ∑ c ∈ univ.erase c₀, t c * U c) / U c₀) := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      have hrest' : ∑ c ∈ univ.erase c₀, t' c * U c = rest := by
        apply Finset.sum_congr rfl
        intro c hc
        simp [t', Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      refine ⟨fun c => ?_, ?_, ?_⟩
      · by_cases h : c = c₀
        · subst h
          rw [Finset.mem_range]
          have : t' c ≤ Ncls n cl c := by simp [t']
          omega
        · simp only [t', Function.update_of_ne h]; exact hbox c
      · rw [hsplit', ht'0]
        have h1 : min (Ncls n cl c₀) ((R - rest) / U c₀) * U c₀ ≤ (R - rest) / U c₀ * U c₀ :=
          Nat.mul_le_mul_right _ (min_le_right _ _)
        have h2 : (R - rest) / U c₀ * U c₀ ≤ R - rest := Nat.div_mul_le_self _ _
        omega
      · rw [hrest', ht'0]
    refine le_trans (Finset.inf_le ht'mem) ?_
    rw [WithTop.coe_le_coe]
    have hmono : topSum n g cl c₀ (t c₀) ≤ topSum n g cl c₀ (t' c₀) :=
      topSum_mono hg0 hle (by rw [ht'0]; exact min_le_left _ _)
    have : ∑ c, topSum n g cl c (t c) ≤ ∑ c, topSum n g cl c (t' c) := by
      apply Finset.sum_le_sum
      intro c _
      by_cases h : c = c₀
      · subst h; exact hmono
      · simp [t', Function.update_of_ne h]
    linarith

end T6c


/-! ## T10 (separable majorant; conditional) -/

section T10

/-- One-dimensional second-order Taylor bound with a uniform bound on the second derivative:
`|φ(1) - φ(0) - φ'(0)| ≤ Q/2` (the Lagrange remainder `φ''(ξ)/2` bounded by `Q/2`). -/
lemma taylor2_bound {φ φ1 φ2 : ℝ → ℝ} {Q : ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ2 t| ≤ Q) :
    |φ 1 - φ 0 - φ1 0| ≤ Q / 2 := by
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ1 t - φ1 0| ≤ Q * t := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ1) (f' := φ2) (C := Q)
      (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := t) (fun x hx => (h2 x hx).hasDerivWithinAt)
      (fun x hx => by simpa using hQ x hx) hconv (by simp) ht
    simpa [abs_of_nonneg ht.1] using this
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo (0 : ℝ) 1) := fun t ht =>
    (h1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  -- upper bound
  have hup : φ 1 - φ 0 - φ1 0 ≤ Q / 2 := by
    let a : ℝ → ℝ := fun t => φ t - t * φ1 0 - Q * t ^ 2 / 2
    have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt a (φ1 t - φ1 0 - Q * t) t := by
      intro t ht
      have := ((h1 t ht).sub ((hasDerivAt_id t).mul_const (φ1 0))).sub
        (((hasDerivAt_pow 2 t).const_mul Q).div_const 2)
      exact this.congr_deriv (by simp; ring)
    have hanti : AntitoneOn a (Set.Icc (0 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos hconv
      · exact fun t ht => (ha t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (ha t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(ha t (Set.Ioo_subset_Icc_self ht)).deriv]
        have := (abs_le.1 (hb t (Set.Ioo_subset_Icc_self ht))).2
        linarith
    have := hanti (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
    simp only [a] at this
    linarith
  have hlo : -(Q / 2) ≤ φ 1 - φ 0 - φ1 0 := by
    let a : ℝ → ℝ := fun t => φ t - t * φ1 0 + Q * t ^ 2 / 2
    have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt a (φ1 t - φ1 0 + Q * t) t := by
      intro t ht
      have := ((h1 t ht).sub ((hasDerivAt_id t).mul_const (φ1 0))).add
        (((hasDerivAt_pow 2 t).const_mul Q).div_const 2)
      exact this.congr_deriv (by simp; ring)
    have hmono : MonotoneOn a (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg hconv
      · exact fun t ht => (ha t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (ha t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(ha t (Set.Ioo_subset_Icc_self ht)).deriv]
        have := (abs_le.1 (hb t (Set.Ioo_subset_Icc_self ht))).1
        linarith
    have := hmono (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
    simp only [a] at this
    linarith
  exact abs_le.2 ⟨hlo, hup⟩

end T10


section T10b

open Set in
/-- Port of `weighted_am_gm_majorant` from the Arah repository (`Arah/BitAllocation.lean`,
read-only source; the Schur-style weighted AM-GM step): for a symmetric entrywise non-negative
`G` and positive weights `p`, `∑_{ij} G_ij u_i u_j ≤ ∑_i (∑_j G_ij p_j / p_i) u_i²`. -/
theorem weighted_am_gm_majorant {m : ℕ} (G : Fin m → Fin m → ℝ) (p u : Fin m → ℝ)
    (hsym : ∀ i j, G i j = G j i) (hG : ∀ i j, 0 ≤ G i j) (hp : ∀ i, 0 < p i) :
    ∑ i : Fin m, ∑ j : Fin m, G i j * u i * u j ≤
      ∑ i : Fin m, (∑ j : Fin m, G i j * (p j / p i)) * u i ^ 2 := by
  have hpair : ∀ i j : Fin m,
      2 * (G i j * u i * u j) ≤
        G i j * (p j / p i) * u i ^ 2 + G i j * (p i / p j) * u j ^ 2 := by
    intro i j
    have hpi : 0 < p i := hp i
    have hpj : 0 < p j := hp j
    have hsq : 0 ≤ (u i * p j - u j * p i) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (u i * p j - u j * p i) ^ 2 / (p i * p j) :=
      div_nonneg hsq (mul_pos hpi hpj).le
    have hcore : 2 * (u i * u j) ≤ (p j / p i) * u i ^ 2 + (p i / p j) * u j ^ 2 := by
      have hid : (p j / p i) * u i ^ 2 + (p i / p j) * u j ^ 2 - 2 * (u i * u j) =
          (u i * p j - u j * p i) ^ 2 / (p i * p j) := by
        field_simp [hpi.ne', hpj.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcore (hG i j)
    linarith
  have hsum_le :
      ∑ i : Fin m, ∑ j : Fin m, 2 * (G i j * u i * u j) ≤
        ∑ i : Fin m, ∑ j : Fin m,
          (G i j * (p j / p i) * u i ^ 2 + G i j * (p i / p j) * u j ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hlhs :
      ∑ i : Fin m, ∑ j : Fin m, 2 * (G i j * u i * u j) =
        2 * ∑ i : Fin m, ∑ j : Fin m, G i j * u i * u j := by
    simp only [← Finset.mul_sum]
  have hswap :
      ∑ i : Fin m, ∑ j : Fin m, G i j * (p i / p j) * u j ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, G i j * (p j / p i) * u i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have hrhs :
      ∑ i : Fin m, ∑ j : Fin m,
          (G i j * (p j / p i) * u i ^ 2 + G i j * (p i / p j) * u j ^ 2) =
        2 * ∑ i : Fin m, (∑ j : Fin m, G i j * (p j / p i)) * u i ^ 2 := by
    simp only [Finset.sum_add_distrib, hswap]
    have hpull :
        ∑ i : Fin m, ∑ j : Fin m, G i j * (p j / p i) * u i ^ 2 =
          ∑ i : Fin m, (∑ j : Fin m, G i j * (p j / p i)) * u i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [hpull]
    ring
  linarith

variable {m : ℕ} {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- `γ_i = ∑_j Γ_ij p_j / p_i`. -/
noncomputable def majGamma (Γ : Fin m → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, Γ i j * (p j / p i)

/-- `U(x)`, the separable majorant (`sign = 1`) and `Lw(x)` (`sign = -1`):
`∑_i [ <g_i, Δ_{i,x_i}> + (sign/2) γ_i u_{i,x_i}² ]` with `<g_i, Δ> = D loss(θ0) (Δ placed in
slot i)` and `u = ‖Δ‖`. -/
noncomputable def majorant (L : (∀ i, V i) → ℝ) (θ0 : ∀ i, V i) (D : ∀ i, V i) (γ : Fin m → ℝ)
    (sign : ℝ) : ℝ :=
  ∑ i, (fderiv ℝ L θ0 (Pi.single i (D i)) + sign / 2 * γ i * ‖D i‖ ^ 2)

/-- The convex hull `K` of `θ0` and the perturbed points `θ0 + Δ(x)`. (The manuscript's `K` omits
`θ0`; the segment from `θ0` to `θ0 + Δ(x)` lies in `K` only if `θ0 ∈ K`, so `θ0` is added.) -/
def majHull {κ : Fin m → Type*} (Δ : ∀ i, κ i → V i) (θ0 : ∀ i, V i) : Set (∀ i, V i) :=
  convexHull ℝ (insert θ0 (Set.range fun x : ∀ i, κ i => θ0 + fun i => Δ i (x i)))

lemma expand_linear {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (B : (∀ i, V i) →L[ℝ] F) (D : ∀ i, V i) : B D = ∑ i, B (Pi.single i (D i)) := by
  conv_lhs => rw [← Finset.univ_sum_single D]
  simp [map_sum]

lemma expand_bilinear (B : (∀ i, V i) →L[ℝ] (∀ i, V i) →L[ℝ] ℝ) (D : ∀ i, V i) :
    B D D = ∑ i, ∑ j, B (Pi.single i (D i)) (Pi.single j (D j)) := by
  have h := expand_linear B D
  rw [h, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => expand_linear (B (Pi.single i (D i))) D

end T10b


section T10c

variable {m : ℕ} {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- **T10 (separable majorant; conditional).** `θ0` the trained weights, option `(i, j)` replaces
`W_i` by `W_i + Δ_ij`, allocation `x` perturbs slot `i` by `Δ_{i,x_i}`; `u_ij = ‖Δ_ij‖`,
`<g_i, ·> = D loss(θ0)` on slot `i`. A1: the loss is `C²` on an open set containing the convex hull
`K` of `θ0` and the perturbed points `{θ0 + Δ(x)}`. A2: `Γ` symmetric, entrywise non-negative with
`|D²loss(ξ)(slot i ∋ a, slot j ∋ b)| ≤ Γ_ij ‖a‖ ‖b‖` for all `ξ ∈ K` (i.e. the block operator norms
`‖H_ij(ξ)‖ ≤ Γ_ij`). Then for every allocation `x`, with `γ_i = ∑_j Γ_ij p_j / p_i` (`p > 0`):
`Lw(x) ≤ loss(θ0 + Δ(x)) - loss(θ0) ≤ U(x)`. -/
theorem separable_majorant {κ : Fin m → Type*} (Δ : ∀ i, κ i → V i) (θ0 : ∀ i, V i)
    (L : (∀ i, V i) → ℝ) (Γ : Fin m → Fin m → ℝ) (hsym : ∀ i j, Γ i j = Γ j i)
    (hnn : ∀ i j, 0 ≤ Γ i j) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (Uo : Set (∀ i, V i)) (hUo : IsOpen Uo) (hKU : majHull Δ θ0 ⊆ Uo)
    (hC2 : ContDiffOn ℝ 2 L Uo)
    (hΓ : ∀ ξ ∈ majHull Δ θ0, ∀ (i j : Fin m) (a : V i) (b : V j),
      |fderiv ℝ (fderiv ℝ L) ξ (Pi.single i a) (Pi.single j b)| ≤ Γ i j * ‖a‖ * ‖b‖)
    (x : ∀ i, κ i) :
    majorant L θ0 (fun i => Δ i (x i)) (majGamma Γ p) (-1) ≤
        L (θ0 + fun i => Δ i (x i)) - L θ0 ∧
      L (θ0 + fun i => Δ i (x i)) - L θ0 ≤ majorant L θ0 (fun i => Δ i (x i)) (majGamma Γ p) 1 := by
  set D : ∀ i, V i := fun i => Δ i (x i) with hD
  set K := majHull Δ θ0 with hK
  have hθ0 : θ0 ∈ K := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hθD : θ0 + D ∈ K :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨x, rfl⟩)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ0 + t • D ∈ K := by
    intro t ht
    have := (convex_convexHull ℝ (insert θ0 (Set.range fun x : ∀ i, κ i => θ0 + fun i => Δ i (x i)))).add_smul_sub_mem
      hθ0 hθD ht
    simp only [add_sub_cancel_left] at this
    exact this
  have hL : ∀ ξ ∈ Uo, DifferentiableAt ℝ L ξ := fun ξ hξ =>
    (hC2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hξ)
  have hL' : ∀ ξ ∈ Uo, DifferentiableAt ℝ (fderiv ℝ L) ξ := fun ξ hξ =>
    ((hC2.fderiv_of_isOpen hUo (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hUo.mem_nhds hξ)
  let ℓ : ℝ → ∀ i, V i := fun t => θ0 + t • D
  have hℓ : ∀ t, HasDerivAt ℓ D t := fun t => by
    exact (((hasDerivAt_id t).smul_const D).const_add θ0).congr_deriv (by simp)
  let φ : ℝ → ℝ := fun t => L (ℓ t)
  let φ1 : ℝ → ℝ := fun t => fderiv ℝ L (ℓ t) D
  let φ2 : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ L) (ℓ t) D D
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t := fun t ht =>
    ((hL _ (hKU (hseg t ht))).hasFDerivAt).comp_hasDerivAt t (hℓ t)
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t := fun t ht => by
    have hF := ((hL' _ (hKU (hseg t ht))).hasFDerivAt).comp_hasDerivAt t (hℓ t)
    have := hF.clm_apply (hasDerivAt_const t D)
    simpa [φ1, φ2, Function.comp_def] using this
  set Q : ℝ := ∑ i, ∑ j, Γ i j * ‖D i‖ * ‖D j‖ with hQ
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ2 t| ≤ Q := by
    intro t ht
    have hξ : ℓ t ∈ K := hseg t ht
    simp only [φ2]
    rw [expand_bilinear (fderiv ℝ (fderiv ℝ L) (ℓ t)) D]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact hΓ _ hξ i j (D i) (D j)
  have htay := taylor2_bound h1 h2 hbound
  have e1 : φ 1 = L (θ0 + D) := by simp [φ, ℓ]
  have e0 : φ 0 = L θ0 := by simp [φ, ℓ]
  have e2 : φ1 0 = fderiv ℝ L θ0 D := by simp [φ1, ℓ]
  rw [e1, e0, e2] at htay
  have hQle : Q ≤ ∑ i, majGamma Γ p i * ‖D i‖ ^ 2 :=
    weighted_am_gm_majorant Γ p (fun i => ‖D i‖) hsym hnn hp
  have hlin := expand_linear (fderiv ℝ L θ0) D
  have hmaj : ∀ sg : ℝ, majorant L θ0 D (majGamma Γ p) sg =
      fderiv ℝ L θ0 D + sg / 2 * ∑ i, majGamma Γ p i * ‖D i‖ ^ 2 := by
    intro sg
    unfold majorant
    rw [Finset.sum_add_distrib, ← hlin, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hmaj, hmaj]
  have := abs_le.1 htay
  constructor <;> nlinarith [this.1, this.2]

/-- **T10, regret bound.** For any allocations `x̂, x*`:
`loss(x̂) - loss(x*) ≤ U(x̂) - Lw(x*)`, hence `≤ U(x̂) - lb` for any lower bound `lb ≤ Lw(x)` of the
separable minorant over all allocations (for example one obtained from T3 or T8). -/
theorem majorant_regret {κ : Fin m → Type*} (Δ : ∀ i, κ i → V i) (θ0 : ∀ i, V i)
    (L : (∀ i, V i) → ℝ) (Γ : Fin m → Fin m → ℝ) (hsym : ∀ i j, Γ i j = Γ j i)
    (hnn : ∀ i j, 0 ≤ Γ i j) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (Uo : Set (∀ i, V i)) (hUo : IsOpen Uo) (hKU : majHull Δ θ0 ⊆ Uo)
    (hC2 : ContDiffOn ℝ 2 L Uo)
    (hΓ : ∀ ξ ∈ majHull Δ θ0, ∀ (i j : Fin m) (a : V i) (b : V j),
      |fderiv ℝ (fderiv ℝ L) ξ (Pi.single i a) (Pi.single j b)| ≤ Γ i j * ‖a‖ * ‖b‖)
    (xh xs : ∀ i, κ i) {lb : ℝ}
    (hlb : lb ≤ majorant L θ0 (fun i => Δ i (xs i)) (majGamma Γ p) (-1)) :
    L (θ0 + fun i => Δ i (xh i)) - L (θ0 + fun i => Δ i (xs i)) ≤
      majorant L θ0 (fun i => Δ i (xh i)) (majGamma Γ p) 1 - lb := by
  have h1 := (separable_majorant Δ θ0 L Γ hsym hnn p hp Uo hUo hKU hC2 hΓ xh).2
  have h2 := (separable_majorant Δ θ0 L Γ hsym hnn p hp Uo hUo hKU hC2 hΓ xs).1
  linarith

end T10c


/-! ## T11 (zero-mean cross terms) -/

section T11

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {n : Fin m → ℕ}

/-- Independence of a block from a function of other blocks. -/
lemma indep_prefix {Z : ∀ i, Fin (n i) → Ω → ℝ}
    (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ) (hmeas : ∀ i a, Measurable (Z i a))
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) (φ : (Fin (n j) → ℝ) → ℝ) (hφ : Measurable φ)
    (g : (∀ i, Fin (n i) → ℝ) → ℝ) (hg : Measurable g)
    (hdep : ∀ v v', (∀ i ∈ S, v i = v' i) → g v = g v') :
    IndepFun (fun ω => φ (fun a => Z j a ω)) (fun ω => g (fun i a => Z i a ω)) μ := by
  classical
  have hD : ∀ i, Measurable (fun ω a => Z i a ω) := fun i => measurable_pi_iff.2 (hmeas i)
  have h := hind.indepFun_finset {j} S (by simpa using hj) hD
  have hφ' : Measurable (fun v : (i : ↥({j} : Finset (Fin m))) → (Fin (n i) → ℝ) =>
      φ (v ⟨j, Finset.mem_singleton_self j⟩)) :=
    hφ.comp (measurable_pi_apply _)
  have hψ : Measurable (fun v : (i : ↥S) → (Fin (n i) → ℝ) =>
      g (fun i => if h : i ∈ S then v ⟨i, h⟩ else 0)) := by
    refine hg.comp (measurable_pi_iff.2 fun i => ?_)
    by_cases h : i ∈ S
    · simp only [h, dite_true]; exact measurable_pi_apply _
    · simp only [h, dite_false]; exact measurable_const
  have := h.comp hφ' hψ
  have e2 : (fun ω => g (fun i a => Z i a ω)) =
      (fun v : (i : ↥S) → (Fin (n i) → ℝ) => g (fun i => if h : i ∈ S then v ⟨i, h⟩ else 0)) ∘
        (fun ω (i : ↥S) => fun a => Z (↑i) a ω) := by
    funext ω
    simp only [Function.comp]
    exact hdep _ _ (fun i hi => by simp [hi])
  rw [e2]
  exact this

end T11


section T11b

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {n : Fin m → ℕ} {Z : ∀ i, Fin (n i) → Ω → ℝ} {s : Fin m → ℝ}

/-- `W_{jb} = ∑_{i<j} ∑_a H_{ij,ab} v_{ia}`. -/
def Wf (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ) (j : Fin m) (b : Fin (n j))
    (v : ∀ i, Fin (n i) → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (· < j), ∑ a, H i j a b * v i a

/-- `T_j = ∑_b W_{jb} v_{jb}`: the part of the cross term that ends in block `j`. -/
def Tf (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ) (j : Fin m) (v : ∀ i, Fin (n i) → ℝ) : ℝ :=
  ∑ b, Wf H j b v * v j b

lemma measurable_Wf (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ) (j : Fin m) (b : Fin (n j)) :
    Measurable (Wf H j b) := by
  unfold Wf
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun a _ => ?_
  exact measurable_const.mul ((measurable_pi_apply a).comp (measurable_pi_apply i))

lemma measurable_Tf (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ) (j : Fin m) :
    Measurable (Tf H j) := by
  unfold Tf
  refine Finset.measurable_sum _ fun b _ => ?_
  exact (measurable_Wf H j b).mul ((measurable_pi_apply b).comp (measurable_pi_apply j))

/-- Pairwise second moments: `E[Z_{ia} Z_{kd}] = δ_{ik} δ_{ad} s_i²`. -/
lemma moment_pair (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hmean : ∀ i a, ∫ ω, Z i a ω ∂μ = 0)
    (hcov : ∀ i a b, ∫ ω, Z i a ω * Z i b ω ∂μ = if a = b then s i ^ 2 else 0)
    (i k : Fin m) (a : Fin (n i)) (d : Fin (n k)) :
    ∫ ω, Z i a ω * Z k d ω ∂μ = if h : i = k then (if a = h ▸ d then s i ^ 2 else 0) else 0 := by
  by_cases h : i = k
  · subst h
    simpa using hcov i a d
  · rw [dif_neg h]
    have hi : IndepFun (fun ω => Z k d ω) (fun ω => Z i a ω) μ :=
      indep_prefix hind hmeas {i} k (by simpa using Ne.symm h) (fun v => v d) (measurable_pi_apply d)
        (fun v => v i a) ((measurable_pi_apply a).comp (measurable_pi_apply i))
        (fun v v' hv => by simp [hv i (Finset.mem_singleton_self i)])
    have := hi.symm.integral_fun_mul_eq_mul_integral (hmeas i a).aestronglyMeasurable
      (hmeas k d).aestronglyMeasurable
    rw [this, hmean i a, zero_mul]

end T11b


section T11c

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {n : Fin m → ℕ} {Z : ∀ i, Fin (n i) → Ω → ℝ} {s : Fin m → ℝ}
  (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ)

/-- `W_{jb}` as a random variable. -/
def Wr (Z : ∀ i, Fin (n i) → Ω → ℝ) (j : Fin m) (b : Fin (n j)) : Ω → ℝ :=
  fun ω => Wf H j b (fun i a => Z i a ω)

/-- `T_j` as a random variable. -/
def Tr (Z : ∀ i, Fin (n i) → Ω → ℝ) (j : Fin m) : Ω → ℝ :=
  fun ω => Tf H j (fun i a => Z i a ω)

variable {H}

lemma memLp_Wr (hL2 : ∀ i a, MemLp (Z i a) 2 μ) (j : Fin m) (b : Fin (n j)) :
    MemLp (Wr H Z j b) 2 μ := by
  unfold Wr Wf
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun a _ => ?_
  exact (hL2 i a).const_mul _

lemma integrable_Z (hL2 : ∀ i a, MemLp (Z i a) 2 μ) (i : Fin m) (a : Fin (n i)) :
    Integrable (Z i a) μ := (hL2 i a).integrable one_le_two

lemma indep_Z_W (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (j : Fin m) (b : Fin (n j)) :
    IndepFun (fun ω => Z j b ω) (Wr H Z j b) μ :=
  indep_prefix hind hmeas (univ.filter (· < j)) j (by simp) (fun v => v b)
    (measurable_pi_apply b) (Wf H j b) (measurable_Wf H j b)
    (fun v v' hv => by
      unfold Wf
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a _ => by rw [hv i hi])

lemma indep_ZZ_WW (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (j : Fin m) (b c : Fin (n j)) :
    IndepFun (fun ω => Z j b ω * Z j c ω) (fun ω => Wr H Z j b ω * Wr H Z j c ω) μ :=
  indep_prefix hind hmeas (univ.filter (· < j)) j (by simp) (fun v => v b * v c)
    ((measurable_pi_apply b).mul (measurable_pi_apply c))
    (fun v => Wf H j b v * Wf H j c v) ((measurable_Wf H j b).mul (measurable_Wf H j c))
    (fun v v' hv => by
      have h : ∀ d, Wf H j d v = Wf H j d v' := fun d => by
        unfold Wf
        exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a _ => by rw [hv i hi]
      rw [h b, h c])

lemma integrable_Tsq (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ) (j : Fin m) :
    Integrable (fun ω => Tr H Z j ω ^ 2) μ := by
  have hT : ∀ ω, Tr H Z j ω ^ 2 =
      ∑ b, ∑ c, (Wr H Z j b ω * Wr H Z j c ω) * (Z j b ω * Z j c ω) := by
    intro ω
    unfold Tr Tf
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Wr]; ring
  simp_rw [hT]
  refine integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => ?_
  have h1 : Integrable (fun ω => Wr H Z j b ω * Wr H Z j c ω) μ :=
    (memLp_Wr hL2 j b).integrable_mul (memLp_Wr hL2 j c)
  have h2 : Integrable (fun ω => Z j b ω * Z j c ω) μ := (hL2 j b).integrable_mul (hL2 j c)
  exact (indep_ZZ_WW hind hmeas j b c).symm.integrable_mul h1 h2

lemma aesm_Tr (hmeas : ∀ i a, Measurable (Z i a)) (j : Fin m) :
    AEStronglyMeasurable (Tr H Z j) μ := by
  have : Measurable (Tr H Z j) :=
    (measurable_Tf H j).comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => hmeas i a)
  exact this.aestronglyMeasurable

lemma memLp_Tr (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ) (j : Fin m) :
    MemLp (Tr H Z j) 2 μ :=
  (memLp_two_iff_integrable_sq (aesm_Tr hmeas j)).2 (integrable_Tsq hind hmeas hL2 j)

end T11c


section T11d

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {n : Fin m → ℕ} {Z : ∀ i, Fin (n i) → Ω → ℝ} {s : Fin m → ℝ}
  {H : ∀ i j, Fin (n i) → Fin (n j) → ℝ}

lemma moment_diff (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hmean : ∀ i a, ∫ ω, Z i a ω ∂μ = 0)
    (hcov : ∀ i a b, ∫ ω, Z i a ω * Z i b ω ∂μ = if a = b then s i ^ 2 else 0)
    {i k : Fin m} (h : i ≠ k) (a : Fin (n i)) (d : Fin (n k)) :
    ∫ ω, Z i a ω * Z k d ω ∂μ = 0 := by
  have := moment_pair hind hmeas hmean hcov i k a d
  simpa [dif_neg h] using this

lemma measurable_Wr (hmeas : ∀ i a, Measurable (Z i a)) (j : Fin m) (b : Fin (n j)) :
    Measurable (Wr H Z j b) :=
  (measurable_Wf H j b).comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => hmeas i a)

lemma integral_Tr_zero (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ)
    (hmean : ∀ i a, ∫ ω, Z i a ω ∂μ = 0) (j : Fin m) : ∫ ω, Tr H Z j ω ∂μ = 0 := by
  have hT : ∀ ω, Tr H Z j ω = ∑ b, Wr H Z j b ω * Z j b ω := fun ω => rfl
  simp_rw [hT]
  have hint : ∀ b ∈ (univ : Finset (Fin (n j))),
      Integrable (fun ω => Wr H Z j b ω * Z j b ω) μ := fun b _ =>
    (memLp_Wr hL2 j b).integrable_mul (hL2 j b)
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [(indep_Z_W hind hmeas j b).symm.integral_fun_mul_eq_mul_integral
    (measurable_Wr hmeas j b).aestronglyMeasurable (hmeas j b).aestronglyMeasurable,
    hmean j b, mul_zero]

lemma orth_Tr (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ)
    (hmean : ∀ i a, ∫ ω, Z i a ω ∂μ = 0) {j k : Fin m} (hjk : j < k) :
    ∫ ω, Tr H Z j ω * Tr H Z k ω ∂μ = 0 := by
  have hT : ∀ ω, Tr H Z j ω * Tr H Z k ω =
      ∑ c, (Tr H Z j ω * Wr H Z k c ω) * Z k c ω := by
    intro ω
    unfold Tr Tf
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by simp only [Wr]; ring
  simp_rw [hT]
  have hind' : ∀ c, IndepFun (fun ω => Z k c ω) (fun ω => Tr H Z j ω * Wr H Z k c ω) μ := by
    intro c
    refine indep_prefix hind hmeas (univ.filter (· < k)) k (by simp) (fun v => v c)
      (measurable_pi_apply c) (fun v => Tf H j v * Wf H k c v)
      ((measurable_Tf H j).mul (measurable_Wf H k c)) ?_
    intro v v' hv
    have h1 : Wf H k c v = Wf H k c v' := by
      unfold Wf
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a _ => by rw [hv i hi]
    have h2 : Tf H j v = Tf H j v' := by
      unfold Tf
      refine Finset.sum_congr rfl fun b _ => ?_
      have hj : v j = v' j := hv j (by simp [hjk])
      have : Wf H j b v = Wf H j b v' := by
        unfold Wf
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a _ => ?_
        have : i < k := lt_trans (Finset.mem_filter.1 hi).2 hjk
        rw [hv i (by simp [this])]
      rw [this, hj]
    rw [h1, h2]
  have hint : ∀ c, Integrable (fun ω => (Tr H Z j ω * Wr H Z k c ω) * Z k c ω) μ := by
    intro c
    have h1 : Integrable (fun ω => Tr H Z j ω * Wr H Z k c ω) μ :=
      (memLp_Tr hind hmeas hL2 j).integrable_mul (memLp_Wr hL2 k c)
    exact (hind' c).symm.integrable_mul h1 (integrable_Z hL2 k c)
  rw [integral_finsetSum _ fun c _ => hint c]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hm : AEStronglyMeasurable (fun ω => Tr H Z j ω * Wr H Z k c ω) μ :=
    (aesm_Tr hmeas j).mul (measurable_Wr hmeas k c).aestronglyMeasurable
  rw [(hind' c).symm.integral_fun_mul_eq_mul_integral hm (hmeas k c).aestronglyMeasurable,
    hmean k c, mul_zero]

end T11d


section T11e

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {n : Fin m → ℕ} {Z : ∀ i, Fin (n i) → Ω → ℝ} {s : Fin m → ℝ}
  {H : ∀ i j, Fin (n i) → Fin (n j) → ℝ}

lemma integral_Tsq (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ)
    (hcov : ∀ i a b, ∫ ω, Z i a ω * Z i b ω ∂μ = if a = b then s i ^ 2 else 0) (j : Fin m) :
    ∫ ω, Tr H Z j ω ^ 2 ∂μ = s j ^ 2 * ∑ b, ∫ ω, Wr H Z j b ω ^ 2 ∂μ := by
  have hT : ∀ ω, Tr H Z j ω ^ 2 =
      ∑ b, ∑ c, (Wr H Z j b ω * Wr H Z j c ω) * (Z j b ω * Z j c ω) := by
    intro ω
    unfold Tr Tf
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Wr]; ring
  have hint : ∀ b c, Integrable (fun ω => (Wr H Z j b ω * Wr H Z j c ω) * (Z j b ω * Z j c ω)) μ := by
    intro b c
    have h1 : Integrable (fun ω => Wr H Z j b ω * Wr H Z j c ω) μ :=
      (memLp_Wr hL2 j b).integrable_mul (memLp_Wr hL2 j c)
    have h2 : Integrable (fun ω => Z j b ω * Z j c ω) μ := (hL2 j b).integrable_mul (hL2 j c)
    exact (indep_ZZ_WW hind hmeas j b c).symm.integrable_mul h1 h2
  simp_rw [hT]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint b c]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => hint b c]
  have hc : ∀ c, ∫ ω, (Wr H Z j b ω * Wr H Z j c ω) * (Z j b ω * Z j c ω) ∂μ =
      (∫ ω, Wr H Z j b ω * Wr H Z j c ω ∂μ) * (if b = c then s j ^ 2 else 0) := by
    intro c
    rw [(indep_ZZ_WW hind hmeas j b c).symm.integral_fun_mul_eq_mul_integral
      (((measurable_Wr hmeas j b).mul (measurable_Wr hmeas j c)).aestronglyMeasurable)
      (((hmeas j b).mul (hmeas j c)).aestronglyMeasurable), hcov j b c]
  simp_rw [hc]
  rw [Finset.sum_eq_single b]
  · simp [sq, mul_comm]
  · intro c _ hcb; simp [Ne.symm hcb]
  · simp

lemma integral_Wsq (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ)
    (hmean : ∀ i a, ∫ ω, Z i a ω ∂μ = 0)
    (hcov : ∀ i a b, ∫ ω, Z i a ω * Z i b ω ∂μ = if a = b then s i ^ 2 else 0)
    (j : Fin m) (b : Fin (n j)) :
    ∫ ω, Wr H Z j b ω ^ 2 ∂μ =
      ∑ i ∈ univ.filter (· < j), s i ^ 2 * ∑ a, (H i j a b) ^ 2 := by
  set S := univ.filter (· < j) with hS
  have hW : ∀ ω, Wr H Z j b ω ^ 2 = ∑ i ∈ S, ∑ k ∈ S, ∑ a, ∑ d,
      (H i j a b * H k j d b) * (Z i a ω * Z k d ω) := by
    intro ω
    unfold Wr Wf
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have hint : ∀ i a k d, Integrable (fun ω => (H i j a b * H k j d b) * (Z i a ω * Z k d ω)) μ :=
    fun i a k d => ((hL2 i a).integrable_mul (hL2 k d)).const_mul _
  simp_rw [hW]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint i a k d]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint i a k d]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint i a i d]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => hint i a i d]
    rw [Finset.sum_eq_single a]
    · rw [integral_const_mul, hcov i a a]; simp; ring
    · intro d _ hda
      rw [integral_const_mul, hcov i a d]; simp [Ne.symm hda]
    · simp
  · intro k _ hki
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint i a k d]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => hint i a k d]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [integral_const_mul, moment_diff hind hmeas hmean hcov (Ne.symm hki) a d]; simp

end T11e


section T11f

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {n : Fin m → ℕ} {Z : ∀ i, Fin (n i) → Ω → ℝ} {s : Fin m → ℝ}

/-- The cross term `X = ∑_{i<j} D_iᵀ H_ij D_j` with `D_i = (Z i a)_a`. -/
def crossTerm (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ) (Z : ∀ i, Fin (n i) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (i < ·), ∑ a, ∑ b, H i j a b * Z i a ω * Z j b ω

lemma crossTerm_eq (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ) (ω : Ω) :
    crossTerm H Z ω = ∑ j, Tr H Z j ω := by
  have h1 : ∀ j, Tr H Z j ω = ∑ i ∈ univ.filter (· < j), ∑ a, ∑ b, H i j a b * Z i a ω * Z j b ω := by
    intro j
    unfold Tr Tf Wf
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  simp_rw [h1]
  unfold crossTerm
  exact (Finset.sum_comm' (fun i j => by simp [and_comm])).symm

/-- **T11 (zero-mean cross terms; exact additivity in expectation).** Let the perturbation blocks
`D_i = (Z i a)_a`, `i = 1..m`, be independent random vectors (`iIndepFun`), square integrable, with
zero mean and `E[D_i D_iᵀ] = s_i² I`. Then for any constant block Hessian `H` the cross term
`X = ∑_{i<j} D_iᵀ H_ij D_j` satisfies `E[X] = 0` and
`Var[X] = ∑_{i<j} s_i² s_j² ‖H_ij‖_F²`. -/
theorem cross_term_moments (H : ∀ i j, Fin (n i) → Fin (n j) → ℝ)
    (hmeas : ∀ i a, Measurable (Z i a)) (hL2 : ∀ i a, MemLp (Z i a) 2 μ)
    (hind : iIndepFun (fun i ω => fun a => Z i a ω) μ) (hmean : ∀ i a, ∫ ω, Z i a ω ∂μ = 0)
    (hcov : ∀ i a b, ∫ ω, Z i a ω * Z i b ω ∂μ = if a = b then s i ^ 2 else 0) :
    ∫ ω, crossTerm H Z ω ∂μ = 0 ∧
      Var[crossTerm H Z; μ] =
        ∑ i, ∑ j ∈ univ.filter (i < ·), s i ^ 2 * s j ^ 2 * ∑ a, ∑ b, (H i j a b) ^ 2 := by
  have hX : crossTerm H Z = fun ω => ∑ j, Tr H Z j ω := funext (crossTerm_eq H)
  have hTint : ∀ j, Integrable (Tr H Z j) μ := fun j =>
    (memLp_Tr hind hmeas hL2 j).integrable one_le_two
  have h0 : ∫ ω, crossTerm H Z ω ∂μ = 0 := by
    rw [hX]
    rw [integral_finsetSum _ fun j _ => hTint j]
    exact Finset.sum_eq_zero fun j _ => integral_Tr_zero hind hmeas hL2 hmean j
  refine ⟨h0, ?_⟩
  have hmeasX : Measurable (crossTerm H Z) := by
    rw [hX]
    exact Finset.measurable_sum _ fun j _ => (measurable_Tf H j).comp
      (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => hmeas i a)
  rw [variance_of_integral_eq_zero hmeasX.aemeasurable h0]
  have hsq : ∀ ω, crossTerm H Z ω ^ 2 = ∑ j, ∑ k, Tr H Z j ω * Tr H Z k ω := by
    intro ω
    rw [crossTerm_eq, sq, Finset.sum_mul_sum]
  have hint : ∀ j k, Integrable (fun ω => Tr H Z j ω * Tr H Z k ω) μ := fun j k =>
    (memLp_Tr hind hmeas hL2 j).integrable_mul (memLp_Tr hind hmeas hL2 k)
  simp_rw [hsq]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  have hdiag : ∀ j, ∫ ω, ∑ k, Tr H Z j ω * Tr H Z k ω ∂μ = ∫ ω, Tr H Z j ω ^ 2 ∂μ := by
    intro j
    rw [integral_finsetSum _ fun k _ => hint j k]
    rw [Finset.sum_eq_single j]
    · simp [sq]
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with h | h
      · have := orth_Tr (H := H) hind hmeas hL2 hmean h
        simpa [mul_comm] using this
      · exact orth_Tr (H := H) hind hmeas hL2 hmean h
    · simp
  simp_rw [hdiag]
  simp_rw [integral_Tsq hind hmeas hL2 hcov, integral_Wsq hind hmeas hL2 hmean hcov]
  -- reorganise `∑_j s_j² ∑_b ∑_{i<j} s_i² ∑_a H²` into `∑_i ∑_{j>i} ...`
  have hre : ∀ j, s j ^ 2 * ∑ b, ∑ i ∈ univ.filter (· < j), s i ^ 2 * ∑ a, (H i j a b) ^ 2 =
      ∑ i ∈ univ.filter (· < j), s i ^ 2 * s j ^ 2 * ∑ a, ∑ b, (H i j a b) ^ 2 := by
    intro j
    have e1 : ∀ i, ∑ b, s i ^ 2 * ∑ a, (H i j a b) ^ 2 = s i ^ 2 * ∑ a, ∑ b, (H i j a b) ^ 2 :=
      fun i => by rw [← Finset.mul_sum, Finset.sum_comm]
    calc s j ^ 2 * ∑ b, ∑ i ∈ univ.filter (· < j), s i ^ 2 * ∑ a, (H i j a b) ^ 2
        = s j ^ 2 * ∑ i ∈ univ.filter (· < j), ∑ b, s i ^ 2 * ∑ a, (H i j a b) ^ 2 := by
          rw [Finset.sum_comm]
      _ = s j ^ 2 * ∑ i ∈ univ.filter (· < j), s i ^ 2 * ∑ a, ∑ b, (H i j a b) ^ 2 := by
          simp_rw [e1]
      _ = ∑ i ∈ univ.filter (· < j), s i ^ 2 * s j ^ 2 * ∑ a, ∑ b, (H i j a b) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hre]
  exact (Finset.sum_comm' (fun i j => by simp [and_comm])).symm

end T11f


/-! ## Feasibility (Section 1: `OPT(B)` is finite iff `B ≥ C0`) -/

theorem OPT_ne_top_iff {m : ℕ} {O : Fin m → Finset (ℕ × ℝ)} (hne : ∀ i, (O i).Nonempty) (B : ℕ) :
    OPT O B ≠ ⊤ ↔ C0 O ≤ B := by
  classical
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    apply h
    unfold OPT
    have : (sel O).filter (fun x => cost x ≤ B) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro x hx hxB
      have := cost_ge_C0 hx
      omega
    rw [this]; simp
  · intro hB
    have hex : ∀ i, ∃ p ∈ O i, p.1 = minCost (O i) := fun i => by
      have hn : (Prod.fst '' (O i : Set (ℕ × ℝ))).Nonempty := (Finset.coe_nonempty.2 (hne i)).image _
      obtain ⟨p, hp, hpe⟩ := Nat.sInf_mem hn
      exact ⟨p, hp, hpe⟩
    choose x hx hxc using hex
    have hxsel : x ∈ sel O := by rw [sel, Fintype.mem_piFinset]; exact hx
    have hcost : cost x ≤ B := by
      have : cost x = C0 O := Finset.sum_congr rfl fun i _ => hxc i
      omega
    intro htop
    have := OPT_le hxsel hcost
    rw [htop] at this
    exact absurd this (by simp)



/-! ## Existence of the hull greedy, and the empty instance -/

section Exist

variable {m : ℕ} {n : Fin m → ℕ} {H : Fin m → ℕ → ℕ × ℝ}

lemma exists_pick (p : Fin m → ℕ) (h : ∃ i, p i < n i) :
    ∃ i, p i < n i ∧ ∀ i', p i' < n i' → slope (H i') (p i') ≤ slope (H i) (p i) := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (univ.filter fun i => p i < n i)
    (fun i => slope (H i) (p i)) (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
  exact ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' => hmax i' (by simp [hi'])⟩

/-- The layer with the largest next-edge slope (ties broken by choice). -/
noncomputable def pick [Nonempty (Fin m)] (H : Fin m → ℕ → ℕ × ℝ) (n : Fin m → ℕ)
    (p : Fin m → ℕ) : Fin m := by
  classical
  exact if h : ∃ i, p i < n i then (exists_pick (H := H) p h).choose else Classical.arbitrary _

lemma pick_spec [Nonempty (Fin m)] (p : Fin m → ℕ) (h : ∃ i, p i < n i) :
    p (pick H n p) < n (pick H n p) ∧
      ∀ i', p i' < n i' → slope (H i') (p i') ≤ slope (H (pick H n p)) (p (pick H n p)) := by
  classical
  unfold pick
  rw [dif_pos h]
  exact (exists_pick (H := H) p h).choose_spec

/-- Positions after `k` greedy steps. -/
noncomputable def stSeq [Nonempty (Fin m)] (H : Fin m → ℕ → ℕ × ℝ) (n : Fin m → ℕ) :
    ℕ → (Fin m → ℕ)
  | 0 => fun _ => 0
  | k + 1 => Function.update (stSeq H n k) (pick H n (stSeq H n k))
      (stSeq H n k (pick H n (stSeq H n k)) + 1)

/-- The greedy order. -/
noncomputable def lyrSeq [Nonempty (Fin m)] (H : Fin m → ℕ → ℕ × ℝ) (n : Fin m → ℕ) (k : ℕ) :
    Fin m := pick H n (stSeq H n k)

lemma posOf_lyrSeq [Nonempty (Fin m)] (k : ℕ) (i : Fin m) :
    posOf (lyrSeq H n) k i = stSeq H n k i := by
  induction k with
  | zero => simp [posOf_zero, stSeq]
  | succ k ih =>
    rw [posOf_succ, ih]
    simp only [stSeq, lyrSeq]
    by_cases h : pick H n (stSeq H n k) = i
    · subst h; simp
    · simp [h, Function.update_of_ne (Ne.symm h)]

/-- **Existence of the hull greedy.** For hulls `H_i` of the layers (with at least one layer) the
greedy order exists: `S = ∑ n_i` steps, each advancing the layer with the largest next-edge slope.
(The manuscript's order — slope descending, ties by layer — is one such order.) -/
theorem exists_chain [Nonempty (Fin m)] {O : Fin m → Finset (ℕ × ℝ)}
    (hH : ∀ i, IsHull (O i) (n i) (H i)) :
    ∃ S lyr, IsChain n H S lyr := by
  classical
  let S : ℕ := ∑ i, n i
  have hinv : ∀ k ≤ S, ∑ i, stSeq H n k i = k ∧ ∀ i, stSeq H n k i ≤ n i := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp [stSeq], fun i => by simp [stSeq]⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have havail : ∃ i, stSeq H n k i < n i := by
        by_contra h
        push Not at h
        have : ∑ i, n i ≤ ∑ i, stSeq H n k i := Finset.sum_le_sum fun i _ => h i
        omega
      obtain ⟨hp, -⟩ := pick_spec (H := H) (stSeq H n k) havail
      refine ⟨?_, fun i => ?_⟩
      · have := Finset.sum_update_of_mem (Finset.mem_univ (pick H n (stSeq H n k)))
          (stSeq H n k) (stSeq H n k (pick H n (stSeq H n k)) + 1)
        simp only [stSeq]
        rw [this]
        have h3 := Finset.add_sum_erase univ (stSeq H n k) (Finset.mem_univ (pick H n (stSeq H n k)))
        have h4 : ∑ x ∈ univ \ {pick H n (stSeq H n k)}, stSeq H n k x =
            ∑ x ∈ univ.erase (pick H n (stSeq H n k)), stSeq H n k x := by
          rw [Finset.sdiff_singleton_eq_erase]
        omega
      · simp only [stSeq]
        by_cases h : i = pick H n (stSeq H n k)
        · subst h; simpa using hp
        · simp [Function.update_of_ne h, h2 i]
  have hfull : ∀ i, stSeq H n S i = n i := by
    obtain ⟨h1, h2⟩ := hinv S le_rfl
    have : ∑ i, stSeq H n S i = ∑ i, n i := h1
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => h2 i)).1 this i (Finset.mem_univ i)
  refine ⟨S, lyrSeq H n, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := hinv k hk.le
    have havail : ∃ i, stSeq H n k i < n i := by
      by_contra h
      push Not at h
      have : ∑ i, n i ≤ ∑ i, stSeq H n k i := Finset.sum_le_sum fun i _ => h i
      omega
    rw [posOf_lyrSeq]
    exact (pick_spec (H := H) (stSeq H n k) havail).1
  · intro k hk
    have hinvk := hinv k (by omega)
    have havail : ∃ i, stSeq H n k i < n i := by
      by_contra h
      push Not at h
      have : ∑ i, n i ≤ ∑ i, stSeq H n k i := Finset.sum_le_sum fun i _ => h i
      have := hinvk.1
      omega
    have havail' : ∃ i, stSeq H n (k + 1) i < n i := by
      by_contra h
      push Not at h
      have h1 := (hinv (k + 1) (by omega)).1
      have : ∑ i, n i ≤ ∑ i, stSeq H n (k + 1) i := Finset.sum_le_sum fun i _ => h i
      omega
    obtain ⟨hp1, hmax1⟩ := pick_spec (H := H) (stSeq H n k) havail
    obtain ⟨hp2, -⟩ := pick_spec (H := H) (stSeq H n (k + 1)) havail'
    unfold stepSl
    rw [posOf_lyrSeq, posOf_lyrSeq]
    simp only [lyrSeq]
    set i1 := pick H n (stSeq H n k) with hi1
    set i2 := pick H n (stSeq H n (k + 1)) with hi2
    have hst : stSeq H n (k + 1) = Function.update (stSeq H n k) i1 (stSeq H n k i1 + 1) := rfl
    by_cases h : i2 = i1
    · have hsucc : stSeq H n (k + 1) i2 = stSeq H n k i1 + 1 := by
        rw [h, hst]; simp
      rw [hsucc, h]
      have hlt : stSeq H n k i1 + 1 < n i1 := by
        have := hp2; rw [hsucc, h] at this; exact this
      exact (hH i1).anti (stSeq H n k i1) (stSeq H n k i1 + 1) (Nat.le_succ _) hlt
    · have hsame : stSeq H n (k + 1) i2 = stSeq H n k i2 := by
        rw [hst, Function.update_of_ne h]
      rw [hsame]
      have : stSeq H n k i2 < n i2 := by rw [← hsame]; exact hp2
      exact hmax1 i2 this
  · intro i
    rw [posOf_lyrSeq]; exact hfull i

/-- The empty instance (`m = 0`): there is exactly one (empty) selection, of cost and distortion
`0`, so `OPT(B) = 0` for every budget `B`. -/
theorem OPT_empty (O : Fin 0 → Finset (ℕ × ℝ)) (B : ℕ) : OPT O B = ((0 : ℝ) : WithTop ℝ) := by
  have hmem : (fun i : Fin 0 => ((0, 0) : ℕ × ℝ)) ∈ sel O := by
    rw [sel, Fintype.mem_piFinset]; intro i; exact i.elim0
  have hsel : sel O = {fun i : Fin 0 => ((0, 0) : ℕ × ℝ)} := by
    ext x
    constructor
    · intro _; simp only [Finset.mem_singleton]; funext i; exact i.elim0
    · intro hx; rw [Finset.mem_singleton] at hx; rw [hx]; exact hmem
  unfold OPT
  rw [hsel]
  simp [cost, dist]

end Exist


/-! ## Existence of the lower convex hull of every nonempty layer -/

section HullExist

/-- Supported by a multiplier `lam ≥ 0`: `p` minimises `d + lam c` over `s`. -/
def Supp (s : Finset (ℕ × ℝ)) (p : ℕ × ℝ) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ ∀ q ∈ s, p.2 + lam * p.1 ≤ q.2 + lam * q.1

/-- Hull vertices (collinear points kept): pruned options on the lower envelope. -/
noncomputable def Vtx (s : Finset (ℕ × ℝ)) : Finset (ℕ × ℝ) := by
  classical exact s.filter fun p => IsPruned s p ∧ Supp s p

lemma mem_Vtx {s : Finset (ℕ × ℝ)} {p : ℕ × ℝ} : p ∈ Vtx s ↔ IsPruned s p ∧ Supp s p := by
  classical
  unfold Vtx
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- Gap slope between two points. -/
noncomputable def sg (a b : ℕ × ℝ) : ℝ := (a.2 - b.2) / ((b.1 : ℝ) - a.1)

lemma vtx_lt {s : Finset (ℕ × ℝ)} {a b : ℕ × ℝ} (ha : a ∈ Vtx s) (hb : b ∈ Vtx s)
    (h : a.1 < b.1) : b.2 < a.2 := by
  by_contra hh
  push Not at hh
  have : a ≤ b := Prod.le_def.2 ⟨h.le, hh⟩
  have := (mem_Vtx.1 hb).1.2 a (mem_Vtx.1 ha).1.1 this
  rw [this] at h
  exact lt_irrefl _ h

lemma vtx_cost_inj {s : Finset (ℕ × ℝ)} {a b : ℕ × ℝ} (ha : a ∈ Vtx s) (hb : b ∈ Vtx s)
    (h : a.1 = b.1) : a = b := by
  rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
  · have : a ≤ b := Prod.le_def.2 ⟨h.le, h2.le⟩
    exact (mem_Vtx.1 hb).1.2 a (mem_Vtx.1 ha).1.1 this
  · exact Prod.ext h h2
  · have : b ≤ a := Prod.le_def.2 ⟨h.ge, h2.le⟩
    exact ((mem_Vtx.1 ha).1.2 b (mem_Vtx.1 hb).1.1 this).symm

lemma exists_first_vtx {s : Finset (ℕ × ℝ)} (hne : s.Nonempty) :
    ∃ q0 ∈ Vtx s, ∀ q ∈ s, q0.1 ≤ q.1 := by
  classical
  obtain ⟨m0, hm0, hm0min⟩ := Finset.exists_min_image s Prod.fst hne
  let T := s.filter fun q => q.1 = m0.1
  obtain ⟨q0, hq0T, hq0min⟩ := Finset.exists_min_image T Prod.snd
    ⟨m0, Finset.mem_filter.2 ⟨hm0, rfl⟩⟩
  have hq0 := Finset.mem_filter.1 hq0T
  have hmin : ∀ q ∈ s, q0.1 ≤ q.1 := fun q hq => by rw [hq0.2]; exact hm0min q hq
  refine ⟨q0, mem_Vtx.2 ⟨⟨hq0.1, fun q hq hle => ?_⟩, ?_⟩, hmin⟩
  · have h1 : q.1 = q0.1 := le_antisymm hle.1 (hmin q hq)
    have h2 := hq0min q (Finset.mem_filter.2 ⟨hq, by rw [h1, hq0.2]⟩)
    exact Prod.ext h1 (le_antisymm hle.2 h2)
  · refine ⟨∑ q ∈ s, |q0.2 - q.2|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun q hq => ?_⟩
    have hb : |q0.2 - q.2| ≤ ∑ q ∈ s, |q0.2 - q.2| :=
      Finset.single_le_sum (f := fun q => |q0.2 - q.2|) (fun _ _ => abs_nonneg _) hq
    set L := ∑ q ∈ s, |q0.2 - q.2|
    rcases (hmin q hq).lt_or_eq with hlt | heq
    · have : (q0.1 : ℝ) + 1 ≤ q.1 := by exact_mod_cast hlt
      have := le_abs_self (q0.2 - q.2)
      have hL : 0 ≤ L := le_trans (abs_nonneg _) hb
      nlinarith
    · have := hq0min q (Finset.mem_filter.2 ⟨hq, by rw [← heq, hq0.2]⟩)
      rw [← heq]
      linarith

lemma exists_last_vtx {s : Finset (ℕ × ℝ)} (hne : s.Nonempty) :
    ∃ q' ∈ Vtx s, (∀ q ∈ s, q'.2 ≤ q.2) ∧ ∀ v ∈ Vtx s, v.1 ≤ q'.1 := by
  obtain ⟨m1, hm1, hm1min⟩ := Finset.exists_min_image s Prod.snd hne
  obtain ⟨q', hq', hle⟩ := exists_pruned_le hm1
  have hmin : ∀ q ∈ s, q'.2 ≤ q.2 := fun q hq => le_trans hle.2 (hm1min q hq)
  have hV : q' ∈ Vtx s := mem_Vtx.2 ⟨hq', 0, le_rfl, fun q hq => by simpa using hmin q hq⟩
  refine ⟨q', hV, hmin, fun v hv => ?_⟩
  by_contra h
  push Not at h
  have hv := mem_Vtx.1 hv
  have : q' ≤ v := Prod.le_def.2 ⟨h.le, hmin v hv.1.1⟩
  have := hv.1.2 q' hq'.1 this
  rw [this] at h
  exact lt_irrefl _ h

/-- Consecutive hull vertices are both minimisers at the gap slope. -/
lemma pair_support {s : Finset (ℕ × ℝ)} {a b : ℕ × ℝ} (ha : a ∈ Vtx s) (hb : b ∈ Vtx s)
    (hab : a.1 < b.1) (hno : ∀ v ∈ Vtx s, ¬ (a.1 < v.1 ∧ v.1 < b.1)) :
    ∀ q ∈ s, a.2 + sg a b * a.1 ≤ q.2 + sg a b * q.1 := by
  intro q hq
  obtain ⟨⟨has, hapr⟩, la, hla0, hla⟩ := mem_Vtx.1 ha
  obtain ⟨⟨hbs, hbpr⟩, lb, hlb0, hlb⟩ := mem_Vtx.1 hb
  have hcpos : (0 : ℝ) < (b.1 : ℝ) - a.1 := by
    have : (a.1 : ℝ) < b.1 := by exact_mod_cast hab
    linarith
  have hbd := vtx_lt ha hb hab
  set σ := sg a b with hσdef
  have hσ : σ * ((b.1 : ℝ) - a.1) = a.2 - b.2 := by
    unfold sg at hσdef; rw [hσdef]; field_simp
  have hσpos : 0 < σ := by
    by_contra h; push Not at h; nlinarith
  have hla' := hla b hbs
  have hlb' := hlb a has
  have h1 : σ ≤ la := by
    by_contra h; push Not at h; nlinarith
  have h2 : lb ≤ σ := by
    by_contra h; push Not at h; nlinarith
  have hab' : a.2 + σ * a.1 = b.2 + σ * b.1 := by nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm, hmmin⟩ := Finset.exists_min_image s (fun r => r.2 + σ * r.1)
    ⟨q, hq⟩
  obtain ⟨q', hq'pr, hle⟩ := exists_pruned_le hm
  have hq1 : (q'.1 : ℝ) ≤ m.1 := by exact_mod_cast hle.1
  have hqmin : ∀ r ∈ s, q'.2 + σ * q'.1 ≤ r.2 + σ * r.1 := fun r hr => by
    have := hmmin r hr
    nlinarith [hle.2]
  have hq'V : q' ∈ Vtx s := mem_Vtx.2 ⟨hq'pr, σ, hσpos.le, hqmin⟩
  have hlt : q'.2 + σ * q'.1 < a.2 + σ * a.1 := lt_of_le_of_lt (hqmin q hq) hcon
  have hA := hla q' hq'pr.1
  have hB := hlb q' hq'pr.1
  have hgt : a.1 < q'.1 := by
    have : (a.1 : ℝ) < q'.1 := by
      by_contra h; push Not at h
      nlinarith
    exact_mod_cast this
  have hlt2 : q'.1 < b.1 := by
    have : (q'.1 : ℝ) < b.1 := by
      by_contra h; push Not at h
      nlinarith
    exact_mod_cast this
  exact hno q' hq'V ⟨hgt, hlt2⟩ |>.elim

end HullExist


section HullExist2

lemma sg_eq {a b : ℕ × ℝ} (hab : a.1 < b.1) : a.2 + sg a b * a.1 = b.2 + sg a b * b.1 := by
  have hc : (b.1 : ℝ) - a.1 ≠ 0 := by
    have : (a.1 : ℝ) < b.1 := by exact_mod_cast hab
    linarith
  unfold sg
  field_simp
  ring

lemma interp {a b l1 l2 l : ℝ} (h1 : l1 ≤ l) (h2 : l ≤ l2) (f1 : 0 ≤ a + l1 * b)
    (f2 : 0 ≤ a + l2 * b) : 0 ≤ a + l * b := by
  rcases le_total 0 b with hb | hb <;> nlinarith

/-- **Existence of the lower convex hull.** Every nonempty finite layer has a hull `IsHull`
(lower convex hull of the options, collinear points kept): the vertices are the pruned options
that minimise `d + lam c` for some `lam ≥ 0`, listed by increasing cost. -/
theorem exists_hull {s : Finset (ℕ × ℝ)} (hne : s.Nonempty) : ∃ n H, IsHull s n H := by
  classical
  obtain ⟨q0, hq0V, hq0min⟩ := exists_first_vtx hne
  obtain ⟨q1, hq1V, hq1min, hq1max⟩ := exists_last_vtx hne
  set V := Vtx s with hVdef
  set C := V.image Prod.fst with hC
  have hVne : V.Nonempty := ⟨q0, hq0V⟩
  have hk : 0 < C.card := Finset.card_pos.2 (hVne.image _)
  set k := C.card with hkdef
  let e := C.orderEmbOfFin (rfl : C.card = k)
  let cj : ℕ → ℕ := fun j => if h : j < k then e ⟨j, h⟩ else 0
  have hcjC : ∀ j, j < k → cj j ∈ C := by
    intro j h
    simp only [cj, dif_pos h]
    exact Finset.orderEmbOfFin_mem C rfl _
  have hcjlt : ∀ j j', j < j' → j' < k → cj j < cj j' := by
    intro j j' h h'
    have h0 : j < k := lt_trans h h'
    simp only [cj, dif_pos h', dif_pos h0]
    exact e.strictMono (by simpa [Fin.lt_def] using h)
  have hcjle : ∀ j j', j ≤ j' → j' < k → cj j ≤ cj j' := by
    intro j j' h h'
    rcases h.lt_or_eq with h | h
    · exact (hcjlt j j' h h').le
    · rw [h]
  have hsurj : ∀ x ∈ C, ∃ j, j < k ∧ cj j = x := by
    intro x hx
    have : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    have hik : (i : ℕ) < k := i.isLt
    refine ⟨i.val, hik, ?_⟩
    simp only [cj, dif_pos hik]
    exact hi
  have hpt : ∀ j, j < k → ∃ v ∈ V, v.1 = cj j := fun j h => Finset.mem_image.1 (hcjC j h)
  let H : ℕ → ℕ × ℝ := fun j => if h : j < k then (hpt j h).choose else (0, 0)
  have hHV : ∀ j, j < k → H j ∈ V ∧ (H j).1 = cj j := by
    intro j h
    simp only [H, dif_pos h]
    exact (hpt j h).choose_spec
  have hHsurj : ∀ v ∈ V, ∃ j, j < k ∧ H j = v := by
    intro v hv
    obtain ⟨j, hj, hjc⟩ := hsurj v.1 (Finset.mem_image_of_mem _ hv)
    exact ⟨j, hj, vtx_cost_inj (hHV j hj).1 hv (by rw [(hHV j hj).2, hjc])⟩
  have hcost_lt : ∀ j, j + 1 < k → (H j).1 < (H (j + 1)).1 := by
    intro j h
    rw [(hHV j (by omega)).2, (hHV (j + 1) h).2]
    exact hcjlt j (j + 1) (Nat.lt_succ_self j) h
  have hdist_lt : ∀ j, j + 1 < k → (H (j + 1)).2 < (H j).2 := fun j h =>
    vtx_lt (hHV j (by omega)).1 (hHV (j + 1) h).1 (hcost_lt j h)
  have hcons : ∀ j, j + 1 < k → ∀ v ∈ V, ¬ ((H j).1 < v.1 ∧ v.1 < (H (j + 1)).1) := by
    intro j h v hv ⟨h1, h2⟩
    obtain ⟨i, hi, hiv⟩ := hHsurj v hv
    rw [← hiv] at h1 h2
    rw [(hHV j (by omega)).2, (hHV i hi).2] at h1
    rw [(hHV i hi).2, (hHV (j + 1) h).2] at h2
    rcases le_or_gt i j with hij | hij
    · have := hcjle i j hij (by omega); omega
    · have := hcjle (j + 1) i hij hi; omega
  have hsupp : ∀ j, j + 1 < k → ∀ q ∈ s,
      (H j).2 + sg (H j) (H (j + 1)) * (H j).1 ≤ q.2 + sg (H j) (H (j + 1)) * q.1 := fun j h =>
    pair_support (hHV j (by omega)).1 (hHV (j + 1) h).1 (hcost_lt j h) (hcons j h)
  have hsuppb : ∀ j, j + 1 < k → ∀ q ∈ s,
      (H (j + 1)).2 + sg (H j) (H (j + 1)) * (H (j + 1)).1 ≤ q.2 + sg (H j) (H (j + 1)) * q.1 := by
    intro j h q hq
    rw [← sg_eq (hcost_lt j h)]
    exact hsupp j h q hq
  have hH0 : H 0 = q0 := by
    obtain ⟨i, hi, hiq⟩ := hHsurj q0 hq0V
    apply vtx_cost_inj (hHV 0 hk).1 hq0V
    apply le_antisymm
    · rw [(hHV 0 hk).2, ← hiq, (hHV i hi).2]; exact hcjle 0 i (Nat.zero_le _) hi
    · exact hq0min _ (mem_Vtx.1 (hHV 0 hk).1).1.1
  have hHl : H (k - 1) = q1 := by
    obtain ⟨i, hi, hiq⟩ := hHsurj q1 hq1V
    apply vtx_cost_inj (hHV (k - 1) (by omega)).1 hq1V
    apply le_antisymm
    · exact hq1max _ (hHV (k - 1) (by omega)).1
    · rw [← hiq, (hHV i hi).2, (hHV (k - 1) (by omega)).2]; exact hcjle i (k - 1) (by omega) (by omega)
  have hmem : ∀ j, j < k → H j ∈ s := fun j h => (mem_Vtx.1 (hHV j h).1).1.1
  refine ⟨k - 1, H, ⟨fun j hj => hmem j (by omega), fun j hj => hcost_lt j (by omega),
    fun j hj => hdist_lt j (by omega), ?_, ?_, ?_⟩⟩
  · -- slopes non-increasing
    have hadj : ∀ j, j + 2 < k + 0 → slope H (j + 1) ≤ slope H j := by
      intro j h
      have hc1 : (0 : ℝ) < ((H (j + 1)).1 : ℝ) - (H j).1 := by
        have : ((H j).1 : ℝ) < (H (j + 1)).1 := by exact_mod_cast hcost_lt j (by omega)
        linarith
      have h1 := hsupp (j + 1) (by omega) (H j) (hmem j (by omega))
      have h2 : sg (H j) (H (j + 1)) * (((H (j + 1)).1 : ℝ) - (H j).1) =
          (H j).2 - (H (j + 1)).2 := by
        unfold sg; field_simp
      unfold slope
      show sg (H (j + 1)) (H (j + 1 + 1)) ≤ sg (H j) (H (j + 1))
      by_contra hcon
      push Not at hcon
      nlinarith
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | step hle ih =>
      rename_i b'
      exact (hadj b' (by omega)).trans (ih (by omega))
  · intro j hj lam hlam hlo hhi q hq
    have hjk : j < k := by omega
    have hdj := (hHV j hjk).2
    -- reformulate as 0 ≤ a + lam * b
    suffices 0 ≤ (q.2 - (H j).2) + lam * ((q.1 : ℝ) - (H j).1) by linarith
    -- lower anchor
    have hlow : ∃ l1, l1 ≤ lam ∧ 0 ≤ (q.2 - (H j).2) + l1 * ((q.1 : ℝ) - (H j).1) := by
      by_cases hl : j < k - 1
      · refine ⟨slope H j, hlo hl, ?_⟩
        have := hsupp j (by omega) q hq
        unfold slope; unfold sg at this; linarith
      · have hjl : j = k - 1 := by omega
        refine ⟨0, hlam, ?_⟩
        rw [hjl, hHl]
        have := hq1min q hq
        linarith
    obtain ⟨l1, hl1, hf1⟩ := hlow
    by_cases hj0 : 0 < j
    · have h2 := hhi hj0
      have hj1 : j - 1 + 1 = j := by omega
      have := hsuppb (j - 1) (by omega) q hq
      rw [hj1] at this
      have e : slope H (j - 1) = sg (H (j - 1)) (H j) := by unfold slope; rw [hj1]; rfl
      rw [e] at h2
      exact interp hl1 h2 hf1 (by linarith)
    · have hj00 : j = 0 := by omega
      have hb : (0 : ℝ) ≤ (q.1 : ℝ) - (H j).1 := by
        rw [hj00, hH0]
        have := hq0min q hq
        have : (q0.1 : ℝ) ≤ q.1 := by exact_mod_cast this
        linarith
      nlinarith
  · intro q hq hs
    have hqV : q ∈ V := mem_Vtx.2 ⟨hq, hs⟩
    obtain ⟨j, hj, hjq⟩ := hHsurj q hqV
    exact ⟨j, by omega, hjq⟩

end HullExist2


section EndToEnd

variable {m : ℕ}

/-- **End to end, raw layers to certificate.** For nonempty finite layers `O` (at least one layer)
and any budget `B ≥ C0`, there are hulls of all layers and a greedy chain, and a state `k` with
`C_k ≤ B < C_{k+1}` (or `k = S`), such that `L(B) ≤ OPT(B) ≤ min(greedy-skip, D_k)` and
`D_k - L(B) = (B - C_k) lam_{k+1} < D_k - D_{k+1}` (if `k < S`). -/
theorem certificate_from_raw [Nonempty (Fin m)] (O : Fin m → Finset (ℕ × ℝ))
    (hne : ∀ i, (O i).Nonempty) {B : ℕ} (hB : C0 O ≤ B) :
    ∃ (n : Fin m → ℕ) (H : Fin m → ℕ → ℕ × ℝ) (S : ℕ) (lyr : ℕ → Fin m) (k : ℕ),
      (∀ i, IsHull (O i) (n i) (H i)) ∧ IsChain n H S lyr ∧ k ≤ S ∧
      stC H lyr k ≤ B ∧ (k < S → B < stC H lyr (k + 1)) ∧
      ((dualL H lyr S k B : ℝ) : WithTop ℝ) ≤ OPT O B ∧
      OPT O B ≤ ((min (skipValue H lyr S B) (stD H lyr k) : ℝ) : WithTop ℝ) ∧
      stD H lyr k - dualL H lyr S k B = ((B : ℝ) - stC H lyr k) * lamNext H lyr S k ∧
      (k < S → ((B : ℝ) - stC H lyr k) * lamNext H lyr S k < stD H lyr k - stD H lyr (k + 1)) := by
  choose n H hH using fun i => exists_hull (hne i)
  obtain ⟨S, lyr, hc⟩ := exists_chain hH
  have h0 : stC H lyr 0 ≤ B := by
    have : stC H lyr 0 = C0 O := by
      unfold stC cost stateSel C0
      exact Finset.sum_congr rfl fun i _ => by
        rw [posOf_zero, hull_minCost (hH i)]
    omega
  let k := Nat.findGreatest (fun k => stC H lyr k ≤ B) S
  have hkS : k ≤ S := Nat.findGreatest_le S
  have hkB : stC H lyr k ≤ B := Nat.findGreatest_spec (P := fun k => stC H lyr k ≤ B) (Nat.zero_le S) h0
  have hnext : k < S → B < stC H lyr (k + 1) := by
    intro hk
    by_contra h
    push Not at h
    have := Nat.le_findGreatest (P := fun k => stC H lyr k ≤ B) (m := k + 1) hk h
    omega
  obtain ⟨g1, g2, g3, -, g4, g5, -⟩ := gap_certificate hH hc hkS hkB hnext
  exact ⟨n, H, S, lyr, k, hH, hc, hkS, hkB, hnext, g1, g5, g3, g4⟩

end EndToEnd


section TopSorted

open Multiset in
lemma list_top_le : ∀ (L : List ℝ), L.Pairwise (· ≥ ·) → ∀ (s : Multiset ℝ) (t : ℕ),
    s ≤ (L : Multiset ℝ) → Multiset.card s = t → s.sum ≤ (L.take t).sum := by
  intro L
  induction L with
  | nil =>
    intro _ s t hs ht
    have : s = 0 := le_zero_iff.1 (by simpa using hs)
    subst this
    simp at ht; subst ht; simp
  | cons a L' ih =>
    intro hp s t hs ht
    rw [List.pairwise_cons] at hp
    obtain ⟨hge, hp'⟩ := hp
    by_cases ha : a ∈ s
    · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
      have hs' : s' ≤ (L' : Multiset ℝ) := by
        have : a ::ₘ s' ≤ a ::ₘ (L' : Multiset ℝ) := by simpa using hs
        exact (Multiset.cons_le_cons_iff a).1 this
      simp only [Multiset.card_cons] at ht
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have := ih hp' s' t' hs' (by omega)
      rw [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
      linarith
    · have hs' : s ≤ (L' : Multiset ℝ) := by
        rw [← Multiset.cons_coe] at hs
        exact (Multiset.le_cons_of_notMem ha).1 hs
      have hih := ih hp' s t hs' ht
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0; simpa using hih
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hlen : t' + 1 ≤ L'.length := by
          have := Multiset.card_le_card hs'
          simpa [ht] using this
        rw [List.sum_take_succ L' t' (by omega)] at hih
        rw [List.take_succ_cons, List.sum_cons]
        have : L'[t'] ≤ a := hge _ (List.getElem_mem _)
        linarith

lemma exists_sub_of_le {ι : Type*} [DecidableEq ι] (f : ι → ℝ) :
    ∀ (u : Multiset ℝ) (E : Finset ι), u ≤ E.val.map f → ∃ F ⊆ E, F.val.map f = u := by
  intro u
  induction u using Multiset.induction_on with
  | empty => intro E _; exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons a u ih =>
    intro E hu
    have ha : a ∈ E.val.map f := Multiset.mem_of_le hu (Multiset.mem_cons_self _ _)
    obtain ⟨e, he, hfe⟩ := Multiset.mem_map.1 ha
    have hE : E.val = e ::ₘ (E.erase e).val := (Multiset.cons_erase he).symm
    rw [hE, Multiset.map_cons, hfe, Multiset.cons_le_cons_iff] at hu
    obtain ⟨F', hF', hFe⟩ := ih (E.erase e) hu
    have hnot : e ∉ F' := fun h => by simpa using hF' h
    refine ⟨insert e F', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact he
      · exact Finset.mem_of_mem_erase (hF' hx)
    · rw [Finset.insert_val_of_notMem hnot, Multiset.map_cons, hfe, hFe]

/-- **T6, `topSum` is the sorted-prefix sum.** For `t ≤ N_c`, the maximum total of `t` drops of the
class equals the sum of the first `t` entries of the multiset of all drops of the class sorted in
decreasing order, i.e. the sum of the `t` largest drops. -/
theorem topSum_eq_sorted {m s : ℕ} {n : Fin m → ℕ} {g : Fin m → ℕ → ℝ} {cl : Fin m → Fin s}
    (c : Fin s) {t : ℕ} (ht : t ≤ Ncls n cl c) :
    topSum n g cl c t =
      (((((cls cl c).sigma fun i => range (n i)).val.map
        (fun e : (Σ _ : Fin m, ℕ) => g e.1 e.2)).sort (· ≥ ·)).take t).sum := by
  classical
  set E := (cls cl c).sigma fun i => range (n i) with hE
  set f : (Σ _ : Fin m, ℕ) → ℝ := fun e => g e.1 e.2 with hf
  set M := E.val.map f with hM
  set L := M.sort (· ≥ ·) with hL
  have hLp : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort M _
  have hLM : (L : Multiset ℝ) = M := Multiset.sort_eq M _
  have hcardM : Multiset.card M = Ncls n cl c := by
    rw [hM, Multiset.card_map]
    show E.card = _
    rw [hE, Finset.card_sigma]; simp [Ncls]
  apply le_antisymm
  · obtain ⟨S, hS, hSe⟩ := topSum_mem (g := g) ht
    rw [← hSe]
    have hSm := Finset.mem_filter.1 hS
    have hfam := hSm.1
    unfold dropFamily at hfam
    rw [Fintype.mem_piFinset] at hfam
    let F := (cls cl c).sigma S
    have hFE : F ⊆ E := Finset.sigma_mono (subset_refl _) (fun i => Finset.mem_powerset.1 (hfam i))
    have hsum : dropSum g cl c S = (F.val.map f).sum := by
      unfold dropSum
      rw [← Finset.sum_eq_multiset_sum, Finset.sum_sigma]
    have hcard : Multiset.card (F.val.map f) = t := by
      rw [Multiset.card_map]
      show F.card = t
      rw [Finset.card_sigma]; exact hSm.2
    have hle : F.val.map f ≤ M := Multiset.map_le_map (Finset.val_le_iff.2 hFE)
    rw [hsum, ← hLM] at *
    exact list_top_le L hLp _ t hle hcard
  · -- realise the sorted prefix by a family of drops
    have hlen : t ≤ L.length := by
      have : Multiset.card (L : Multiset ℝ) = L.length := by simp
      rw [← this, hLM, hcardM]; exact ht
    let u : Multiset ℝ := ((L.take t : List ℝ) : Multiset ℝ)
    have hu : u ≤ E.val.map f := by
      rw [← hM, ← hLM]
      exact Multiset.coe_le.2 (List.take_sublist _ _).subperm
    obtain ⟨F, hFE, hFu⟩ := exists_sub_of_le f u E hu
    let S : Fin m → Finset ℕ := fun i => (F.filter fun e => e.1 = i).image Sigma.snd
    have hSfam : S ∈ dropFamily n := by
      unfold dropFamily; rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_powerset]
      intro l hl
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hl
      have := Finset.mem_filter.1 he
      have h2 := hFE this.1
      rw [hE, Finset.mem_sigma] at h2
      rw [← this.2]; exact h2.2
    have hFsig : F = (cls cl c).sigma S := by
      ext e
      constructor
      · intro he
        have h2 := hFE he
        rw [hE, Finset.mem_sigma] at h2
        rw [Finset.mem_sigma]
        exact ⟨h2.1, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩, rfl⟩⟩
      · intro he
        rw [Finset.mem_sigma] at he
        obtain ⟨e', he', hs⟩ := Finset.mem_image.1 he.2
        have h1 := (Finset.mem_filter.1 he').2
        have : e' = e := by
          rcases e with ⟨a, b⟩; rcases e' with ⟨a', b'⟩
          simp only at h1 hs
          subst h1; subst hs; rfl
        rw [← this]; exact (Finset.mem_filter.1 he').1
    have hcardS : ∑ i ∈ cls cl c, (S i).card = t := by
      rw [← Finset.card_sigma, ← hFsig]
      have : Multiset.card u = t := by
        simp [u, List.length_take, hlen]
      rw [← this, ← hFu, Multiset.card_map]; rfl
    have hmemS : S ∈ Fam n cl c t := Finset.mem_filter.2 ⟨hSfam, hcardS⟩
    have hval : dropSum g cl c S = (L.take t).sum := by
      unfold dropSum
      rw [← Finset.sum_sigma (cls cl c) S (fun e : (Σ _ : Fin m, ℕ) => g e.1 e.2), ← hFsig,
        Finset.sum_eq_multiset_sum]
      rw [hFu]; simp [u]
    rw [← hval]
    exact le_topSum hmemS

end TopSorted


/-- **The empty instance (`m = 0`), all statements.** With no layers there is one (empty)
selection of cost and distortion `0`: `C0 = 0`, `OPT(B) = 0` for every budget (so `L(B) = D_0 = 0`
brackets it, T1-T3 hold with the empty selection, and T7 holds with equality because the floor and
ceiling instances are also empty instances). The chain model needs `m ≥ 1`
(`lyr : ℕ → Fin m`), so `m = 0` is handled here. -/
theorem empty_instance (O : Fin 0 → Finset (ℕ × ℝ)) :
    C0 O = 0 ∧ (∀ B, OPT O B = ((0 : ℝ) : WithTop ℝ)) ∧
      (∀ G B, OPT (floorInst G O) B = ((0 : ℝ) : WithTop ℝ) ∧
        OPT (ceilInst G O) B = ((0 : ℝ) : WithTop ℝ)) := by
  refine ⟨by simp [C0], fun B => OPT_empty O B, fun G B => ⟨OPT_empty _ B, OPT_empty _ B⟩⟩


/-! ## Uniqueness of the hull and of the greedy data -/

section HullUnique

/-- Pruned options of a layer have pairwise distinct costs. -/
lemma pruned_cost_inj {s : Finset (ℕ × ℝ)} {p q : ℕ × ℝ} (hp : IsPruned s p)
    (hq : IsPruned s q) (h : p.1 = q.1) : p = q := by
  rcases le_total p.2 q.2 with h2 | h2
  · exact hq.2 p hp.1 ⟨h.le, h2⟩
  · exact (hp.2 q hq.1 ⟨h.ge, h2⟩).symm

/-- Every hull vertex is a pruned option and minimises `d + lam c` for some `lam ≥ 0`. -/
lemma hull_vertex_props {s : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull s n H) {j : ℕ}
    (hj : j ≤ n) :
    IsPruned s (H j) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ q' ∈ s, (H j).2 + lam * (H j).1 ≤ q'.2 + lam * q'.1 := by
  obtain ⟨lam, hlam0, hlo, hhi⟩ : ∃ lam : ℝ, 0 < lam ∧ (j < n → slope H j ≤ lam) ∧
      (0 < j → lam ≤ slope H (j - 1)) := by
    by_cases hjn : j < n
    · exact ⟨slope H j, slope_pos h hjn, fun _ => le_rfl,
        fun _ => h.anti (j - 1) j (by omega) hjn⟩
    · by_cases hj0 : 0 < j
      · exact ⟨slope H (j - 1), slope_pos h (by omega), fun hh => absurd hh hjn, fun _ => le_rfl⟩
      · exact ⟨1, one_pos, fun hh => absurd hh hjn, fun hh => absurd hh hj0⟩
  have hmin := h.env j hj lam hlam0.le hlo hhi
  refine ⟨⟨h.mem j hj, fun q' hq' hle => ?_⟩, lam, hlam0.le, hmin⟩
  have h1 := hmin q' hq'
  have hle1 : (q'.1 : ℝ) ≤ (H j).1 := by exact_mod_cast hle.1
  have hle2 : q'.2 ≤ (H j).2 := hle.2
  have h3 : lam * ((H j).1 : ℝ) ≤ lam * q'.1 := by linarith
  have h4 : ((H j).1 : ℝ) ≤ q'.1 := le_of_mul_le_mul_left h3 hlam0
  have e1 : q'.1 = (H j).1 := by exact_mod_cast le_antisymm hle1 h4
  have e2 : q'.2 = (H j).2 := by
    have : lam * (q'.1 : ℝ) = lam * (H j).1 := by rw [e1]
    linarith
  exact Prod.ext e1 e2

/-- The vertex set of a hull is exactly the set of pruned options that minimise `d + lam c` for
some `lam ≥ 0`; it depends on the layer only. -/
lemma hull_mem_iff {s : Finset (ℕ × ℝ)} {n : ℕ} {H : ℕ → ℕ × ℝ} (h : IsHull s n H)
    (q : ℕ × ℝ) :
    (IsPruned s q ∧ ∃ lam : ℝ, 0 ≤ lam ∧ ∀ q' ∈ s, q.2 + lam * q.1 ≤ q'.2 + lam * q'.1) ↔
      ∃ j ≤ n, H j = q := by
  constructor
  · rintro ⟨hp, hl⟩
    exact h.complete q hp hl
  · rintro ⟨j, hj, rfl⟩
    exact hull_vertex_props h hj

/-- **Uniqueness of the lower convex hull.** Two `IsHull` witnesses of the same layer have the
same length and the same vertices `H 0, ..., H n`. (Values `H j` for `j > n` are not constrained
by `IsHull`; they are never used.) -/
theorem IsHull.unique {s : Finset (ℕ × ℝ)} {n n' : ℕ} {H H' : ℕ → ℕ × ℝ} (h : IsHull s n H)
    (h' : IsHull s n' H') : n = n' ∧ ∀ j ≤ n, H j = H' j := by
  have hmem : ∀ j ≤ n, ∃ j' ≤ n', H' j' = H j := fun j hj =>
    (hull_mem_iff h' _).1 (hull_vertex_props h hj)
  have hmem' : ∀ j ≤ n', ∃ j' ≤ n, H j' = H' j := fun j hj =>
    (hull_mem_iff h _).1 (hull_vertex_props h' hj)
  have hmono : StrictMono (fun j : Fin (n + 1) => (H j).1) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simpa using h.cost_lt i i.2
  have hmono' : StrictMono (fun j : Fin (n' + 1) => (H' j).1) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simpa using h'.cost_lt i i.2
  have hcs : (univ.image fun j : Fin (n + 1) => (H j).1) =
      univ.image fun j : Fin (n' + 1) => (H' j).1 := by
    ext c
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨j', hj', hj'e⟩ := hmem a (by omega)
      exact ⟨⟨j', by omega⟩, by simp [hj'e]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨j', hj', hj'e⟩ := hmem' a (by omega)
      exact ⟨⟨j', by omega⟩, by simp [hj'e]⟩
  have hcard : (univ.image fun j : Fin (n + 1) => (H j).1).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hmono.injective]; simp
  have hcard' : (univ.image fun j : Fin (n' + 1) => (H' j).1).card = n' + 1 := by
    rw [Finset.card_image_of_injective _ hmono'.injective]; simp
  have hn : n = n' := by
    rw [hcs] at hcard
    omega
  subst hn
  have hf := Finset.orderEmbOfFin_unique (s := univ.image fun j : Fin (n + 1) => (H j).1) hcard
    (f := fun j : Fin (n + 1) => (H j).1) (fun x => by simp) hmono
  have hf' := Finset.orderEmbOfFin_unique (s := univ.image fun j : Fin (n + 1) => (H j).1) hcard
    (f := fun j : Fin (n + 1) => (H' j).1) (fun x => by rw [hcs]; simp) hmono'
  refine ⟨rfl, fun j hj => ?_⟩
  have hc : (H j).1 = (H' j).1 := congrFun (hf.trans hf'.symm) ⟨j, by omega⟩
  exact pruned_cost_inj (hull_vertex_props h hj).1 (hull_vertex_props h' hj).1 hc

variable {m : ℕ} {O : Fin m → Finset (ℕ × ℝ)} {n n' : Fin m → ℕ}
  {H H' : Fin m → ℕ → ℕ × ℝ} {S S' : ℕ} {lyr lyr' : ℕ → Fin m}

/-- Hulls of all layers of an instance are unique (lengths and vertices). -/
lemma hulls_unique (hH : ∀ i, IsHull (O i) (n i) (H i)) (hH' : ∀ i, IsHull (O i) (n' i) (H' i)) :
    n = n' ∧ ∀ i, ∀ j ≤ n i, H i j = H' i j :=
  ⟨funext fun i => ((hH i).unique (hH' i)).1, fun i => ((hH i).unique (hH' i)).2⟩

lemma slope_congr {n : ℕ} {H H' : ℕ → ℕ × ℝ} (h : ∀ j ≤ n, H j = H' j) {e : ℕ} (he : e < n) :
    slope H e = slope H' e := by
  unfold slope
  rw [h e he.le, h (e + 1) he]

lemma sum_posOf (lyr : ℕ → Fin m) (k : ℕ) : ∑ i, posOf lyr k i = k := by
  induction k with
  | zero => simp [posOf_zero]
  | succ k ih =>
    simp_rw [posOf_succ]
    rw [Finset.sum_add_distrib, ih]
    simp

/-- The number of steps of a greedy chain is `∑ n_i`. -/
lemma IsChain.S_eq (hc : IsChain n H S lyr) : S = ∑ i, n i := by
  rw [← sum_posOf lyr S]
  exact Finset.sum_congr rfl fun i _ => hc.full i

lemma stepSl_of_eq {k : ℕ} {i : Fin m} (hk : lyr k = i) :
    stepSl H lyr k = slope (H i) (posOf lyr k i) := by
  subst hk
  rfl

lemma posOf_lt_of_lt {a b : ℕ} {i : Fin m} (ha : lyr a = i) (hab : a < b) :
    posOf lyr a i < posOf lyr b i := by
  have h1 := posOf_succ lyr a i
  rw [_root_.if_pos ha] at h1
  have := posOf_mono lyr i (show a + 1 ≤ b by omega)
  omega

/-- The number of edges (over all layers) of slope `≥ t`. -/
noncomputable def edgeCount (n : Fin m → ℕ) (H : Fin m → ℕ → ℕ × ℝ) (t : ℝ) : ℕ :=
  ∑ i, ((range (n i)).filter fun e => t ≤ slope (H i) e).card

/-- The number of greedy steps of slope `≥ t` does not depend on the order. -/
lemma count_steps (hc : IsChain n H S lyr) (t : ℝ) :
    ((range S).filter fun k => t ≤ stepSl H lyr k).card = edgeCount n H t := by
  rw [Finset.card_eq_sum_card_fiberwise (f := lyr) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun k _ => posOf lyr k i) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    obtain ⟨⟨hkS, ht⟩, hki⟩ := hk
    have hr := hc.room k hkS
    rw [hki] at hr
    rw [stepSl_of_eq hki] at ht
    exact ⟨hr, ht⟩
  · intro a ha b hb hab
    simp only [mem_filter] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (posOf_lt_of_lt ha.2 h).ne
    · exact h
    · exact absurd hab (posOf_lt_of_lt hb.2 h).ne'
  · intro e he
    simp only [mem_filter, mem_range] at he
    obtain ⟨j, -, hjS, hji, hje⟩ := exists_next lyr i 0 e S (Nat.zero_le S)
      (by rw [posOf_zero]; exact Nat.zero_le _) (by rw [hc.full i]; exact he.1)
    refine ⟨j, ?_, hje⟩
    simp only [mem_filter, mem_range]
    refine ⟨⟨hjS, ?_⟩, hji⟩
    rw [stepSl_of_eq hji, hje]
    exact he.2

lemma lt_card_iff {a : ℕ → ℝ} {S : ℕ} (ha : ∀ k k', k ≤ k' → k' < S → a k' ≤ a k) {k : ℕ}
    (hk : k < S) (t : ℝ) :
    t ≤ a k ↔ k < ((range S).filter fun j => t ≤ a j).card := by
  constructor
  · intro ht
    have hsub : range (k + 1) ⊆ (range S).filter fun j => t ≤ a j := by
      intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_range]
      exact ⟨by omega, ht.trans (ha j k (by omega) hk)⟩
    have := Finset.card_le_card hsub
    simp at this
    omega
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hsub : ((range S).filter fun j => t ≤ a j) ⊆ range k := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      rw [mem_range]
      by_contra hjk
      push Not at hjk
      have := ha k j hjk hj.1
      linarith [hj.2]
    have := Finset.card_le_card hsub
    simp at this
    omega

/-- Two sequences non-increasing on `[0, S)` with the same counting function are equal. -/
lemma seq_eq_of_count {a b : ℕ → ℝ} {S : ℕ} (ha : ∀ k k', k ≤ k' → k' < S → a k' ≤ a k)
    (hb : ∀ k k', k ≤ k' → k' < S → b k' ≤ b k)
    (hcnt : ∀ t, ((range S).filter fun j => t ≤ a j).card =
      ((range S).filter fun j => t ≤ b j).card) {k : ℕ} (hk : k < S) : a k = b k := by
  apply le_antisymm
  · exact (lt_card_iff hb hk (a k)).2 (by
      rw [← hcnt (a k)]; exact (lt_card_iff ha hk (a k)).1 le_rfl)
  · exact (lt_card_iff ha hk (b k)).2 (by
      rw [hcnt (b k)]; exact (lt_card_iff hb hk (b k)).1 le_rfl)

/-- **The step slopes are determined by the layers.** For any hulls and any greedy orders
(tie-breaking), the number of steps and the sequence `lam_1 ≥ ... ≥ lam_S` coincide: it is the
non-increasing arrangement of the multiset of all hull-edge slopes. -/
theorem chain_slopes_unique (hH : ∀ i, IsHull (O i) (n i) (H i))
    (hH' : ∀ i, IsHull (O i) (n' i) (H' i)) (hc : IsChain n H S lyr)
    (hc' : IsChain n' H' S' lyr') :
    S = S' ∧ ∀ k < S, stepSl H lyr k = stepSl H' lyr' k := by
  obtain ⟨hn, hHH⟩ := hulls_unique hH hH'
  subst hn
  have hS : S = S' := hc.S_eq.trans hc'.S_eq.symm
  subst hS
  refine ⟨rfl, fun k hk => seq_eq_of_count (a := stepSl H lyr) (b := stepSl H' lyr')
    (fun k k' h h' => hc.anti' h h') (fun k k' h h' => hc'.anti' h h') ?_ hk⟩
  intro t
  rw [count_steps hc, count_steps hc']
  unfold edgeCount
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply Finset.filter_congr
  intro e he
  rw [mem_range] at he
  rw [slope_congr (hHH i) he]

/-- `lam_{k+1}` (with `lam_{S+1} = 0`) is determined by the layers, for every `k`. -/
theorem chain_lamNext_unique (hH : ∀ i, IsHull (O i) (n i) (H i))
    (hH' : ∀ i, IsHull (O i) (n' i) (H' i)) (hc : IsChain n H S lyr)
    (hc' : IsChain n' H' S' lyr') (k : ℕ) :
    lamNext H lyr S k = lamNext H' lyr' S' k := by
  obtain ⟨hS, hsl⟩ := chain_slopes_unique hH hH' hc hc'
  subst hS
  unfold lamNext
  split_ifs with h
  · exact hsl k h
  · rfl

/-- A state index `k` is *tie-free* when it does not lie inside a block of equal step slopes:
`k = 0`, `k = S`, or `lam_{k+1} < lam_k` strictly. -/
def Clean (H : Fin m → ℕ → ℕ × ℝ) (lyr : ℕ → Fin m) (S k : ℕ) : Prop :=
  k = 0 ∨ k = S ∨ stepSl H lyr k < stepSl H lyr (k - 1)

lemma stepSl_le_lamNext (hc : IsChain n H S lyr) {k j : ℕ} (hkj : k ≤ j) (hj : j < S) :
    stepSl H lyr j ≤ lamNext H lyr S k := by
  have hkS : k < S := by omega
  unfold lamNext
  rw [_root_.if_pos hkS]
  exact hc.anti' hkj hj

lemma lamNext_lt_stepSl (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k j : ℕ}
    (hk : k ≤ S) (hcl : Clean H lyr S k) (hj : j < k) :
    lamNext H lyr S k < stepSl H lyr j := by
  by_cases hkS : k < S
  · have hL : lamNext H lyr S k = stepSl H lyr k := by simp [lamNext, hkS]
    rw [hL]
    rcases hcl with h | h | h
    · omega
    · omega
    · exact h.trans_le (hc.anti' (by omega) (by omega))
  · have hL : lamNext H lyr S k = 0 := by simp [lamNext, hkS]
    rw [hL]
    exact stepSl_pos hH hc (by omega)

/-- At a tie-free index, the position of every layer is the number of its edges with slope
strictly above `lam_{k+1}`; so the state depends only on the hulls and `lam_{k+1}`. -/
lemma posOf_cut (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k : ℕ}
    (hk : k ≤ S) (hcl : Clean H lyr S k) (i : Fin m) :
    posOf lyr k i =
      ((range (n i)).filter fun e => lamNext H lyr S k < slope (H i) e).card := by
  have hset : ((range (n i)).filter fun e => lamNext H lyr S k < slope (H i) e) =
      range (posOf lyr k i) := by
    ext e
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨he, hlt⟩
      obtain ⟨j, -, hjS, hji, hje⟩ := exists_next lyr i 0 e S (Nat.zero_le S)
        (by rw [posOf_zero]; exact Nat.zero_le _) (by rw [hc.full i]; exact he)
      have hjk : j < k := by
        by_contra hjk
        push Not at hjk
        have := stepSl_le_lamNext hc hjk hjS
        rw [stepSl_of_eq hji, hje] at this
        linarith
      have := posOf_mono lyr i (Nat.succ_le_of_lt hjk)
      rw [posOf_succ, _root_.if_pos hji, hje] at this
      omega
    · intro he
      refine ⟨lt_of_lt_of_le he (hc.pos_le hk i), ?_⟩
      obtain ⟨j, -, hjk, hji, hje⟩ := exists_next lyr i 0 e k (Nat.zero_le k)
        (by rw [posOf_zero]; exact Nat.zero_le _) he
      rw [← hje, ← stepSl_of_eq hji]
      exact lamNext_lt_stepSl hH hc hk hcl hjk
  rw [hset, card_range]

/-- **The greedy states at tie-free indices are determined by the layers.** For any hull
witnesses and any greedy orders, if `k` is tie-free (`lam_{k+1} < lam_k`, or `k ∈ {0, S}`) then the
positions, the selection `x^k`, and `C_k`, `D_k` agree. -/
theorem chain_state_unique (hH : ∀ i, IsHull (O i) (n i) (H i))
    (hH' : ∀ i, IsHull (O i) (n' i) (H' i)) (hc : IsChain n H S lyr)
    (hc' : IsChain n' H' S' lyr') {k : ℕ} (hk : k ≤ S) (hcl : Clean H lyr S k) :
    S = S' ∧ Clean H' lyr' S' k ∧ (∀ i, posOf lyr k i = posOf lyr' k i) ∧
      stateSel H lyr k = stateSel H' lyr' k ∧ stC H lyr k = stC H' lyr' k ∧
      stD H lyr k = stD H' lyr' k := by
  obtain ⟨hn, hHH⟩ := hulls_unique hH hH'
  subst hn
  obtain ⟨hS, hsl⟩ := chain_slopes_unique hH hH' hc hc'
  have hl := chain_lamNext_unique hH hH' hc hc'
  subst hS
  have hcl' : Clean H' lyr' S k := by
    by_cases hkS : k < S
    · rcases hcl with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ?_)
        rw [← hsl k hkS, ← hsl (k - 1) (by omega)]
        exact h
    · exact Or.inr (Or.inl (by omega))
  have hpos : ∀ i, posOf lyr k i = posOf lyr' k i := by
    intro i
    rw [posOf_cut hH hc hk hcl i, posOf_cut hH' hc' hk hcl' i, hl k]
    congr 1
    apply Finset.filter_congr
    intro e he
    rw [mem_range] at he
    rw [slope_congr (hHH i) he]
  have hstate : stateSel H lyr k = stateSel H' lyr' k := by
    funext i
    unfold stateSel
    rw [← hpos i]
    exact hHH i _ (hc.pos_le hk i)
  exact ⟨rfl, hcl', hpos, hstate, by unfold stC; rw [hstate], by unfold stD; rw [hstate]⟩

/-- **A bracketing state with tie-free ends is determined by the layers.** If `C_k ≤ B < C_{k+1}`
in one chain and both `k` and `k+1` (when `k < S`) are tie-free, then the same `k` brackets `B` in
any other chain over any other hull witnesses, with the same `D_k`, `C_k` and `L(B)`. -/
theorem bracket_unique (hH : ∀ i, IsHull (O i) (n i) (H i))
    (hH' : ∀ i, IsHull (O i) (n' i) (H' i)) (hc : IsChain n H S lyr)
    (hc' : IsChain n' H' S' lyr') {k B : ℕ} (hk : k ≤ S) (hcl : Clean H lyr S k)
    (hcl1 : k < S → Clean H lyr S (k + 1)) (hCk : stC H lyr k ≤ B)
    (hnext : k < S → B < stC H lyr (k + 1)) :
    k ≤ S' ∧ stC H' lyr' k ≤ B ∧ (k < S' → B < stC H' lyr' (k + 1)) ∧
      stC H' lyr' k = stC H lyr k ∧ stD H' lyr' k = stD H lyr k ∧
      dualL H' lyr' S' k B = dualL H lyr S k B := by
  obtain ⟨hS, -, -, -, hC, hD⟩ := chain_state_unique hH hH' hc hc' hk hcl
  subst hS
  have hl := chain_lamNext_unique hH hH' hc hc' k
  refine ⟨hk, by rw [← hC]; exact hCk, fun hks => ?_, hC.symm, hD.symm, ?_⟩
  · obtain ⟨-, -, -, -, hC1, -⟩ := chain_state_unique hH hH' hc hc' (Nat.succ_le_of_lt hks)
      (hcl1 hks)
    rw [← hC1]
    exact hnext hks
  · unfold dualL
    rw [← hC, ← hD, ← hl]

end HullUnique

/-! ## The dual bound `L(B)` is the Lagrangian dual optimum -/

section DualOpt

variable {m : ℕ} {O : Fin m → Finset (ℕ × ℝ)} {n : Fin m → ℕ} {H : Fin m → ℕ → ℕ × ℝ}
  {S : ℕ} {lyr : ℕ → Fin m}

/-- The Lagrangian value `min_x (D(x) + lam (C(x) - B))` over all selections of `O`. -/
noncomputable def lagMin (O : Fin m → Finset (ℕ × ℝ)) (lam : ℝ) (B : ℕ) : ℝ :=
  ⨅ x : {x // x ∈ sel O}, (dist x.1 + lam * ((cost x.1 : ℝ) - B))

lemma lagMin_le {x : Sel m} (hx : x ∈ sel O) (lam : ℝ) (B : ℕ) :
    lagMin O lam B ≤ dist x + lam * ((cost x : ℝ) - B) :=
  ciInf_le (f := fun z : {x // x ∈ sel O} => dist z.1 + lam * ((cost z.1 : ℝ) - B))
    (Set.finite_range _).bddBelow (⟨x, hx⟩ : {x // x ∈ sel O})

lemma lagMin_eq {x : Sel m} (hx : x ∈ sel O) {lam : ℝ} {B : ℕ}
    (hmin : ∀ y ∈ sel O, dist x + lam * ((cost x : ℝ) - B) ≤ dist y + lam * ((cost y : ℝ) - B)) :
    lagMin O lam B = dist x + lam * ((cost x : ℝ) - B) := by
  have : Nonempty {x // x ∈ sel O} := ⟨⟨x, hx⟩⟩
  exact le_antisymm (lagMin_le hx lam B) (le_ciInf fun z => hmin z.1 z.2)

/-- The Lagrangian dual optimum `max_{lam ≥ 0} min_x (D(x) + lam (C(x) - B))`, defined from the
layers alone. -/
noncomputable def dualOpt (O : Fin m → Finset (ℕ × ℝ)) (B : ℕ) : ℝ :=
  sSup (Set.range fun lam : {l : ℝ // 0 ≤ l} => lagMin O lam.1 B)

/-- **`L(B)` is the Lagrangian dual optimum.** For a bracketing state `k` (`C_k ≤ B`, and
`B < C_{k+1}` if `k < S`) of any hull witnesses and any greedy order, `L(B) = D_k - (B - C_k)
lam_{k+1}` is the largest value of `lam ↦ min_x (D(x) + lam (C(x) - B))` over `lam ≥ 0`
(attained at `lam_{k+1}`). -/
theorem dualL_isGreatest (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k B : ℕ}
    (hk : k ≤ S) (hCk : stC H lyr k ≤ B) (hnext : k < S → B < stC H lyr (k + 1)) :
    IsGreatest (Set.range fun lam : {l : ℝ // 0 ≤ l} => lagMin O lam.1 B)
      (dualL H lyr S k B) := by
  have hCkR : (stC H lyr k : ℝ) ≤ B := by exact_mod_cast hCk
  have hlam := lamNext_nonneg hH hc k
  have hx := stateSel_mem hH hc hk
  constructor
  · refine ⟨⟨lamNext H lyr S k, hlam⟩, ?_⟩
    show lagMin O (lamNext H lyr S k) B = dualL H lyr S k B
    have hmin : ∀ y ∈ sel O,
        dist (stateSel H lyr k) + lamNext H lyr S k * ((cost (stateSel H lyr k) : ℝ) - B) ≤
          dist y + lamNext H lyr S k * ((cost y : ℝ) - B) := by
      intro y hy
      have := lemma_L_next hH hc hk y hy
      unfold stD stC at this
      linarith
    rw [lagMin_eq hx hmin]
    unfold dualL stD stC
    ring
  · rintro r ⟨⟨lam, hl0⟩, rfl⟩
    show lagMin O lam B ≤ dualL H lyr S k B
    have h1 : lagMin O lam B ≤ stD H lyr k + lam * ((stC H lyr k : ℝ) - B) :=
      lagMin_le hx lam B
    rcases Nat.lt_or_ge k S with hks | hks
    · obtain ⟨hlt, hrel⟩ := step_relation hH hc hks
      have hx1 := stateSel_mem hH hc (Nat.succ_le_of_lt hks)
      have h2 : lagMin O lam B ≤ stD H lyr (k + 1) + lam * ((stC H lyr (k + 1) : ℝ) - B) :=
        lagMin_le hx1 lam B
      have hL : lamNext H lyr S k = stepSl H lyr k := by simp [lamNext, hks]
      have hB1 : (B : ℝ) ≤ stC H lyr (k + 1) := by exact_mod_cast (hnext hks).le
      unfold dualL
      rw [hL]
      rcases le_total (stepSl H lyr k) lam with hle | hle
      · have := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hCkR)
        nlinarith
      · have := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hB1)
        nlinarith
    · have hL : lamNext H lyr S k = 0 := by simp [lamNext, Nat.not_lt.2 hks]
      unfold dualL
      rw [hL]
      have := mul_nonneg hl0 (sub_nonneg.2 hCkR)
      nlinarith

/-- `L(B) = dualOpt O B` for every bracketing state of every hull witness and greedy order. -/
theorem dualL_eq_dualOpt (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr) {k B : ℕ}
    (hk : k ≤ S) (hCk : stC H lyr k ≤ B) (hnext : k < S → B < stC H lyr (k + 1)) :
    dualL H lyr S k B = dualOpt O B :=
  (dualL_isGreatest hH hc hk hCk hnext).csSup_eq.symm

/-- **The certificate's lower bound `L(B)` is independent of the hull witness and of the
tie-breaking order**, and of the bracketing state chosen. -/
theorem dualL_independent {n' : Fin m → ℕ} {H' : Fin m → ℕ → ℕ × ℝ} {S' : ℕ}
    {lyr' : ℕ → Fin m} (hH : ∀ i, IsHull (O i) (n i) (H i)) (hc : IsChain n H S lyr)
    (hH' : ∀ i, IsHull (O i) (n' i) (H' i)) (hc' : IsChain n' H' S' lyr') {k k' B : ℕ}
    (hk : k ≤ S) (hCk : stC H lyr k ≤ B) (hnext : k < S → B < stC H lyr (k + 1))
    (hk' : k' ≤ S') (hCk' : stC H' lyr' k' ≤ B) (hnext' : k' < S' → B < stC H' lyr' (k' + 1)) :
    dualL H lyr S k B = dualL H' lyr' S' k' B := by
  rw [dualL_eq_dualOpt hH hc hk hCk hnext, dualL_eq_dualOpt hH' hc' hk' hCk' hnext']

end DualOpt

/-! ## Tie-breaking: the bracketing `D_k` is not independent -/

noncomputable section TieExample

def tA : List (ℕ × ℝ) := [(0, 3), (1, 1)]
def tB : List (ℕ × ℝ) := [(0, 5), (2, 1)]
def tO : Fin 2 → Finset (ℕ × ℝ) := ![tA.toFinset, tB.toFinset]
def tH : Fin 2 → ℕ → ℕ × ℝ := ![lv tA, lv tB]
def tn : Fin 2 → ℕ := ![1, 1]
def tlyr1 : ℕ → Fin 2 := fun k => [0, 1].getD k 0
def tlyr2 : ℕ → Fin 2 := fun k => [1, 0].getD k 0

lemma t_hull : ∀ i, IsHull (tO i) (tn i) (tH i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show IsHull tA.toFinset 1 (lv tA)
    refine isHull_of_list tA (by simp [tA]) ?_ ?_ ?_
    · intro j hj; interval_cases j; norm_num [lv, tA]
    · intro j hj; interval_cases j; norm_num [lv, tA]
    · intro e e' hee he'
      interval_cases e'; interval_cases e; exact le_rfl
  · show IsHull tB.toFinset 1 (lv tB)
    refine isHull_of_list tB (by simp [tB]) ?_ ?_ ?_
    · intro j hj; interval_cases j; norm_num [lv, tB]
    · intro j hj; interval_cases j; norm_num [lv, tB]
    · intro e e' hee he'
      interval_cases e'; interval_cases e; exact le_rfl

lemma t_steps : stepSl tH tlyr1 0 = 2 ∧ stepSl tH tlyr1 1 = 2 ∧ stepSl tH tlyr2 0 = 2 ∧
    stepSl tH tlyr2 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : posOf tlyr1 0 (tlyr1 0) = 0 := by decide
    have h2 : tlyr1 0 = 0 := by decide
    unfold stepSl; rw [h1, h2]; norm_num [slope, tH, lv, tA]
  · have h1 : posOf tlyr1 1 (tlyr1 1) = 0 := by decide
    have h2 : tlyr1 1 = 1 := by decide
    unfold stepSl; rw [h1, h2]; norm_num [slope, tH, lv, tB]
  · have h1 : posOf tlyr2 0 (tlyr2 0) = 0 := by decide
    have h2 : tlyr2 0 = 1 := by decide
    unfold stepSl; rw [h1, h2]; norm_num [slope, tH, lv, tB]
  · have h1 : posOf tlyr2 1 (tlyr2 1) = 0 := by decide
    have h2 : tlyr2 1 = 0 := by decide
    unfold stepSl; rw [h1, h2]; norm_num [slope, tH, lv, tA]

lemma t_chain1 : IsChain tn tH 2 tlyr1 := by
  obtain ⟨e0, e1, -, -⟩ := t_steps
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have : k = 0 := by omega
    subst this
    simp [e0, e1]
  · intro i; fin_cases i <;> decide

lemma t_chain2 : IsChain tn tH 2 tlyr2 := by
  obtain ⟨-, -, e0, e1⟩ := t_steps
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> decide
  · intro k hk
    have : k = 0 := by omega
    subst this
    simp [e0, e1]
  · intro i; fin_cases i <;> decide

lemma t_opt : OPT tO 1 = ((6 : ℝ) : WithTop ℝ) := by
  refine opt_eq_of (x := (![(1, 1), (0, 5)] : Sel 2)) ?_ ?_ ?_ ?_
  · rw [sel, Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [tO, tA, tB]
  · simp [cost, Fin.sum_univ_two]
  · simp [dist, Fin.sum_univ_two]; norm_num
  · intro y hy hyB
    rw [sel, Fintype.mem_piFinset] at hy
    have h0 := hy 0
    have h1 := hy 1
    simp [tO, tA, tB] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp [cost, dist, Fin.sum_univ_two, h0, h1] at hyB ⊢ <;> norm_num

/-- **Ties in the greedy order change `D_k`, not `L(B)`.** Layers `[(0,3),(1,1)]` and
`[(0,5),(2,1)]` have hulls with both edge slopes `2`, so both orders `0, 1` and `1, 0` are greedy
chains. For `B = 1` the first chain brackets `B` by state 1 (`C_1 = 1`, `D_1 = 6`), the second by
state 0 (`D_0 = 8`); state 1 itself differs (`(C_1, D_1) = (1, 6)` versus `(2, 4)`). Both give
`L(1) = 6 = OPT(1)`, and the slope sequence is `(2, 2)` in both. -/
theorem tie_breaking_example :
    (∀ i, IsHull (tO i) (tn i) (tH i)) ∧ IsChain tn tH 2 tlyr1 ∧ IsChain tn tH 2 tlyr2 ∧
    (stepSl tH tlyr1 0 = 2 ∧ stepSl tH tlyr1 1 = 2 ∧ stepSl tH tlyr2 0 = 2 ∧
      stepSl tH tlyr2 1 = 2) ∧
    (stC tH tlyr1 1 = 1 ∧ stD tH tlyr1 1 = 6) ∧ (stC tH tlyr2 1 = 2 ∧ stD tH tlyr2 1 = 4) ∧
    (stC tH tlyr1 1 ≤ 1 ∧ 1 < stC tH tlyr1 2) ∧ (stC tH tlyr2 0 ≤ 1 ∧ 1 < stC tH tlyr2 1) ∧
    stD tH tlyr1 1 = 6 ∧ stD tH tlyr2 0 = 8 ∧
    dualL tH tlyr1 2 1 1 = 6 ∧ dualL tH tlyr2 2 0 1 = 6 ∧ OPT tO 1 = ((6 : ℝ) : WithTop ℝ) := by
  have a10 : posOf tlyr1 1 0 = 1 := by decide
  have a11 : posOf tlyr1 1 1 = 0 := by decide
  have a20 : posOf tlyr1 2 0 = 1 := by decide
  have a21 : posOf tlyr1 2 1 = 1 := by decide
  have b00 : posOf tlyr2 0 0 = 0 := by decide
  have b01 : posOf tlyr2 0 1 = 0 := by decide
  have b10 : posOf tlyr2 1 0 = 0 := by decide
  have b11 : posOf tlyr2 1 1 = 1 := by decide
  obtain ⟨e0, e1, e2, e3⟩ := t_steps
  refine ⟨t_hull, t_chain1, t_chain2, ⟨e0, e1, e2, e3⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, t_opt⟩
  · simp [stC, cost, stateSel, Fin.sum_univ_two, a10, a11, tH, lv, tA, tB]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, a10, a11, tH, lv, tA, tB]; norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, b10, b11, tH, lv, tA, tB]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, b10, b11, tH, lv, tA, tB]; norm_num
  · simp [stC, cost, stateSel, Fin.sum_univ_two, a10, a11, tH, lv, tA, tB]
  · simp [stC, cost, stateSel, Fin.sum_univ_two, a20, a21, tH, lv, tA, tB]
  · simp [stC, cost, stateSel, Fin.sum_univ_two, b00, b01, tH, lv, tA, tB]
  · simp [stC, cost, stateSel, Fin.sum_univ_two, b10, b11, tH, lv, tA, tB]
  · simp [stD, dist, stateSel, Fin.sum_univ_two, a10, a11, tH, lv, tA, tB]; norm_num
  · simp [stD, dist, stateSel, Fin.sum_univ_two, b00, b01, tH, lv, tA, tB]; norm_num
  · unfold dualL lamNext
    have hl : (if 1 < 2 then stepSl tH tlyr1 1 else 0) = 2 := by simp [e1]
    rw [hl]
    simp [stC, stD, cost, dist, stateSel, Fin.sum_univ_two, a10, a11, tH, lv, tA, tB]
    norm_num
  · unfold dualL lamNext
    have hl : (if 0 < 2 then stepSl tH tlyr2 0 else 0) = 2 := by simp [e2]
    rw [hl]
    simp [stC, stD, cost, dist, stateSel, Fin.sum_univ_two, b00, b01, tH, lv, tA, tB]
    norm_num

end TieExample

end Formal.Stats.BitAllocation
