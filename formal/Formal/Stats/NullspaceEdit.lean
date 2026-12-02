import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Null-Space Constrained Weight Editing, Minimum-Norm Rank-One Edits, and Capacity Walls

Five exact linear-algebraic theorems for direct weight editing with activation preservation:
1. `nullspace_zero_drift`: Any linear update `Δ ∘ P` whose projector `P` annihilates every
   preserved input `x_i` (`P x_i = 0`) leaves all preserved outputs identically unchanged.
2. `min_norm_rank1_edit`: Unique minimum-norm rank-1 edit `w* = w + ((v - ⟨w, k⟩) / ‖k‖^2) • k`
   satisfying `⟨w*, k⟩ = v` with exact Pythagorean excess `‖w' - w‖^2 = ‖w* - w‖^2 + ‖w' - w*‖^2`.
3. `null_proj_rank1_edit`: Null-space-projected rank-1 edit along `k_perp` (`k_perp ⊥ span{p_j}`)
   simultaneously preserves every `⟨w, p_j⟩`, hits `⟨w*, k⟩ = v`, and incurs exact norm-squared
   inflation factor `‖k‖^2 / ‖k_perp‖^2 ≥ 1`.
4. `seq_edit_orthogonality`: Sequential rank-1 edit cross-interference `α₂ ⟨u₂, k₁⟩` vanishes
   iff `u₂ ⊥ k₁`, with exact Pythagorean norm decomposition when `u₁ ⊥ u₂`.
5. `edit_capacity_wall`: Linear consistency impossibility: whenever `k ∈ span{p_j}`, every
   preservation-respecting weight `w'` is forced to satisfy `⟨w', k⟩ = ⟨w, k⟩`, making any
   `v ≠ ⟨w, k⟩` impossible.
-/

namespace Formal.Stats.NullspaceEdit

open scoped BigOperators

/-- **Theorem 1 (Null-Space Projected Weight Update Zero-Drift Identity).**
For linear maps `W, Δ : E →ₗ[ℝ] F` and `P : E →ₗ[ℝ] E`, if `P (x i) = 0` for all `i : Fin m`,
then the updated operator `W + Δ.comp P` agrees identically with `W` on every preserved input `x i`. -/
theorem nullspace_zero_drift {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ}
    (W Δ : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (x : Fin m → E) (hnull : ∀ i : Fin m, P (x i) = 0) :
    ∀ i : Fin m, (W + Δ.comp P) (x i) = W (x i) := by
  intro i
  simp [hnull i]

/-- **Theorem 2 (Minimum-Norm Rank-One Weight Edit & Pythagorean Global Optimality).**
In any real inner product space, given base weight `w`, nonzero key `k` (`0 < ‖k‖^2`), and
target value `v : ℝ`, the rank-one edit `wStar = w + ((v - ⟨w, k⟩) / ‖k‖^2) • k` satisfies:
(a) Exact target match: `⟨wStar, k⟩ = v`;
(b) Exact Pythagorean optimality: for EVERY `w'` with `⟨w', k⟩ = v`,
    `‖w' - w‖^2 = ‖wStar - w‖^2 + ‖w' - wStar‖^2` and `‖wStar - w‖^2 ≤ ‖w' - w‖^2`. -/
theorem min_norm_rank1_edit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w k : E) (hk : 0 < ‖k‖ ^ 2) (v : ℝ) :
    let wStar : E := w + ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k
    @inner ℝ E _ wStar k = v ∧
      ∀ w' : E, @inner ℝ E _ w' k = v →
        ‖w' - w‖ ^ 2 = ‖wStar - w‖ ^ 2 + ‖w' - wStar‖ ^ 2 ∧
          ‖wStar - w‖ ^ 2 ≤ ‖w' - w‖ ^ 2 := by
  intro wStar
  have hk0 : ‖k‖ ≠ 0 := by intro h; rw [h] at hk; norm_num at hk
  have hhit : @inner ℝ E _ wStar k = v := by
    dsimp [wStar]
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hk0]
    ring
  refine ⟨hhit, ?_⟩
  intro w' hw'
  have hdecomp : w' - w = (wStar - w) + (w' - wStar) := by abel
  have horth : @inner ℝ E _ (wStar - w) (w' - wStar) = 0 := by
    have hdiff : wStar - w = ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k := by
      dsimp [wStar]; abel
    rw [hdiff, inner_smul_left, real_inner_comm (w' - wStar) k, inner_sub_left, hw', hhit,
      sub_self, mul_zero]
  have hpyth : ‖w' - w‖ ^ 2 = ‖wStar - w‖ ^ 2 + ‖w' - wStar‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth]
    ring
  exact ⟨hpyth, by nlinarith [sq_nonneg ‖w' - wStar‖]⟩

/-- **Theorem 3 (Null-Space-Projected Rank-One Edit & Exact Preservation Cost Factor).**
Let `k = k_par + k_perp` be an orthogonal decomposition (`⟨k_par, k_perp⟩ = 0`) where `k_perp`
lies in the orthogonal complement of all preserved keys `p : Fin m → E` (`∀ j, ⟨k_perp, p j⟩ = 0`)
and `0 < ‖k_perp‖^2`. Setting `wStar = w + ((v - ⟨w, k⟩) / ‖k_perp‖^2) • k_perp`:
(a) All preserved activations are unchanged: `∀ j, ⟨wStar, p j⟩ = ⟨w, p j⟩`;
(b) Exact target match: `⟨wStar, k⟩ = v`;
(c) Exact squared edit norm `‖wStar - w‖^2 = (v - ⟨w, k⟩)^2 / ‖k_perp‖^2 ≥ (v - ⟨w, k⟩)^2 / ‖k‖^2`. -/
theorem null_proj_rank1_edit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w k kPar kPerp : E) (p : Fin m → E) (v : ℝ)
    (hsplit : k = kPar + kPerp) (horth_k : @inner ℝ E _ kPar kPerp = 0)
    (hnull : ∀ j : Fin m, @inner ℝ E _ kPerp (p j) = 0) (hkp : 0 < ‖kPerp‖ ^ 2) :
    let wStar : E := w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp
    (∀ j : Fin m, @inner ℝ E _ wStar (p j) = @inner ℝ E _ w (p j)) ∧
      @inner ℝ E _ wStar k = v ∧
      ‖wStar - w‖ ^ 2 = (v - @inner ℝ E _ w k) ^ 2 / ‖kPerp‖ ^ 2 ∧
      (v - @inner ℝ E _ w k) ^ 2 / ‖k‖ ^ 2 ≤ ‖wStar - w‖ ^ 2 := by
  intro wStar
  have hkp0 : ‖kPerp‖ ≠ 0 := by intro h; rw [h] at hkp; norm_num at hkp
  have hk_norm_sq : ‖k‖ ^ 2 = ‖kPar‖ ^ 2 + ‖kPerp‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth_k]; ring
  have hk_ge : ‖kPerp‖ ^ 2 ≤ ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖kPar‖]
  have hpres : ∀ j : Fin m, @inner ℝ E _ wStar (p j) = @inner ℝ E _ w (p j) := fun j => by
    dsimp [wStar]
    rw [inner_add_left, inner_smul_left, hnull j, mul_zero, add_zero]
  have hhit : @inner ℝ E _ wStar k = v := by
    dsimp [wStar]
    have hkkp : @inner ℝ E _ kPerp k = ‖kPerp‖ ^ 2 := by
      rw [hsplit, inner_add_right, real_inner_comm kPar kPerp, horth_k, zero_add,
        real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_smul_left, hkkp]
    simp only [conj_trivial]
    field_simp [hkp0]
    ring
  have hnorm_eq : ‖wStar - w‖ ^ 2 = (v - @inner ℝ E _ w k) ^ 2 / ‖kPerp‖ ^ 2 := by
    have hdiff : wStar - w = ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp := by
      dsimp [wStar]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    field_simp [hkp0]
  refine ⟨hpres, hhit, hnorm_eq, ?_⟩
  rw [hnorm_eq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hkp hk_ge

/-- **Theorem 4 (Sequential Edit Cross-Interference & Orthogonality Characterization).**
Applying two sequential edits `w₁ = w + α₁ • u₁` and `w₂ = w₁ + α₂ • u₂`:
(a) Activation drift of edit 2 on key `k₁` equals `⟨w₂, k₁⟩ - ⟨w₁, k₁⟩ = α₂ * ⟨u₂, k₁⟩`;
(b) Total squared edit norm obeys `‖w₂ - w‖^2 = α₁^2 ‖u₁‖^2 + α₂^2 ‖u₂‖^2 + 2 α₁ α₂ ⟨u₁, u₂⟩`,
    decoupling additively whenever `⟨u₁, u₂⟩ = 0`. -/
theorem seq_edit_orthogonality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w u₁ u₂ k₁ : E) (α₁ α₂ : ℝ) :
    let w₁ : E := w + α₁ • u₁
    let w₂ : E := w₁ + α₂ • u₂
    @inner ℝ E _ w₂ k₁ - @inner ℝ E _ w₁ k₁ = α₂ * @inner ℝ E _ u₂ k₁ ∧
      ‖w₂ - w‖ ^ 2 = α₁ ^ 2 * ‖u₁‖ ^ 2 + α₂ ^ 2 * ‖u₂‖ ^ 2 +
        2 * α₁ * α₂ * @inner ℝ E _ u₁ u₂ := by
  intro w₁ w₂
  refine ⟨?_, ?_⟩
  · dsimp [w₂]
    rw [inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  · have hdiff : w₂ - w = α₁ • u₁ + α₂ • u₂ := by dsimp [w₂, w₁]; abel
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring

/-- **Theorem 5 (Linear Consistency Edit Capacity Impossibility Wall).**
If an edit key `k` lies in the linear span of preserved keys `p : Fin m → E`
(`k = ∑ j, c j • p j`), then EVERY weight `w'` preserving `∀ j, ⟨w', p j⟩ = ⟨w, p j⟩`
is forced to satisfy `⟨w', k⟩ = ⟨w, k⟩`. Hence any target `v ≠ ⟨w, k⟩` is strictly infeasible. -/
theorem edit_capacity_wall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w w' k : E) (p : Fin m → E) (c : Fin m → ℝ)
    (hspan : k = ∑ j : Fin m, c j • p j)
    (hpres : ∀ j : Fin m, @inner ℝ E _ w' (p j) = @inner ℝ E _ w (p j)) :
    @inner ℝ E _ w' k = @inner ℝ E _ w k := by
  rw [hspan, inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, inner_smul_right, hpres j]

end Formal.Stats.NullspaceEdit
