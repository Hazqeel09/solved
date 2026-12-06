import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Null-space constrained weight editing: elementary inner-product-space facts

Textbook linear algebra (least-norm solutions of linear constraints; Luenberger 1969, ch. 3, projection theorem), all
`known`.  Weight-editing methods (ROME, Meng et al. 2022; AlphaEdit, Fang et al. 2024) are
motivation only; nothing here models a language model.
* `nullspace_zero_drift`: preserved inputs in `ker P` are unchanged by `W + Δ∘P`.
* `min_norm_rank1_edit`, `min_norm_rank1_unique`: minimum-norm solution of `⟨w',k⟩ = v`.
* `null_proj_rank1_edit`, `null_proj_rank1_optimal`, `null_proj_rank1_unique`: with `kPerp` the component of `k` orthogonal to
  the preserved keys, the edit along `kPerp` is the unique minimum-norm edit preserving all keys,
  at cost `‖k‖²/‖kPerp‖²` times the unconstrained minimum.
* `seq_edit_orthogonality`, `seq_edit_zero_drift_iff`: interference of sequential rank-one edits.
* `edit_capacity_wall`: `k ∈ span p` forces `⟨w',k⟩ = ⟨w,k⟩` (one direction only).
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

/-- **Uniqueness of the minimum-norm rank-one edit.**  With `wStar` as in `min_norm_rank1_edit`,
any `w'` with `⟨w', k⟩ = v` and `‖w' - w‖ ≤ ‖wStar - w‖` equals `wStar`. -/
theorem min_norm_rank1_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w k : E) (hk : 0 < ‖k‖ ^ 2) (v : ℝ) (w' : E) (hw' : @inner ℝ E _ w' k = v)
    (hle : ‖w' - w‖ ≤ ‖w + ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k - w‖) :
    w' = w + ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k := by
  obtain ⟨_, h⟩ := min_norm_rank1_edit w k hk v
  obtain ⟨hp, _⟩ := h w' hw'
  have h0 := norm_nonneg (w' - w)
  have h1 : ‖w' - w‖ ^ 2 ≤ ‖w + ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k - w‖ ^ 2 :=
    pow_le_pow_left₀ h0 hle 2
  have h2 : ‖w' - (w + ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w' - (w + ((v - @inner ℝ E _ w k) / ‖k‖ ^ 2) • k)‖]
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

/-- **Constrained minimum-norm edit** (least-norm solution of linear constraints; Luenberger 1969,
ch. 3 projection theorem).  Let `k = kPar + kPerp` with `kPar = ∑ c j • p j` in the span of the preserved keys,
`kPerp ⟂ p j` for all `j`, and `kPerp ≠ 0`.  Put `δ = v - ⟨w,k⟩` and
`wStar = w + (δ / ‖kPerp‖²) • kPerp`.  Then `wStar` preserves every `⟨·, p j⟩`, hits `⟨wStar,k⟩ = v`,
and for EVERY `w'` meeting all these constraints
`‖w' - w‖² = ‖wStar - w‖² + ‖w' - wStar‖²` (so `wStar` is the minimiser; uniqueness is `null_proj_rank1_unique`).  Moreover
`‖wStar - w‖² · ‖kPerp‖² = δ²`, i.e. the cost relative to the unconstrained minimum `δ²/‖k‖²`
is exactly `‖k‖²/‖kPerp‖²`. -/
theorem null_proj_rank1_optimal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w k kPar kPerp : E) (p : Fin m → E) (c : Fin m → ℝ) (v : ℝ)
    (hsplit : k = kPar + kPerp) (hpar : kPar = ∑ j : Fin m, c j • p j)
    (hnull : ∀ j : Fin m, @inner ℝ E _ kPerp (p j) = 0) (hkp : 0 < ‖kPerp‖ ^ 2) :
    let wStar : E := w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp
    (∀ j, @inner ℝ E _ wStar (p j) = @inner ℝ E _ w (p j)) ∧ @inner ℝ E _ wStar k = v ∧
      (∀ w' : E, (∀ j, @inner ℝ E _ w' (p j) = @inner ℝ E _ w (p j)) → @inner ℝ E _ w' k = v →
        ‖w' - w‖ ^ 2 = ‖wStar - w‖ ^ 2 + ‖w' - wStar‖ ^ 2) ∧
      ‖wStar - w‖ ^ 2 * ‖kPerp‖ ^ 2 = (v - @inner ℝ E _ w k) ^ 2 ∧
      ‖wStar - w‖ ^ 2 * ‖k‖ ^ 2 = (‖k‖ ^ 2 / ‖kPerp‖ ^ 2) * (v - @inner ℝ E _ w k) ^ 2 := by
  intro wStar
  have hkp0 : ‖kPerp‖ ≠ 0 := by intro h; rw [h] at hkp; norm_num at hkp
  have horth : @inner ℝ E _ kPar kPerp = 0 := by
    rw [hpar, sum_inner]
    exact Finset.sum_eq_zero fun j _ => by
      rw [inner_smul_left, real_inner_comm, hnull j]; simp
  obtain ⟨hpres, hhit, hnorm, _⟩ := null_proj_rank1_edit w k kPar kPerp p v hsplit horth hnull hkp
  have hdiff : wStar - w = ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp := by
    dsimp [wStar]; abel
  refine ⟨hpres, hhit, ?_, ?_, ?_⟩
  · intro w' hp hv
    have hd1 : @inner ℝ E _ (w' - wStar) k = 0 := by
      rw [inner_sub_left, hv, hhit, sub_self]
    have hd2 : @inner ℝ E _ (w' - wStar) kPar = 0 := by
      rw [hpar, inner_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [inner_smul_right, inner_sub_left, hp j, hpres j, sub_self, mul_zero]
    have hd3 : @inner ℝ E _ (w' - wStar) kPerp = 0 := by
      have : @inner ℝ E _ (w' - wStar) k =
          @inner ℝ E _ (w' - wStar) kPar + @inner ℝ E _ (w' - wStar) kPerp := by
        rw [hsplit, inner_add_right]
      linarith
    have hdec : w' - w = (wStar - w) + (w' - wStar) := by abel
    rw [hdec, norm_add_sq_real, hdiff, inner_smul_left, real_inner_comm (w' - wStar) kPerp, hd3]
    simp
  · rw [hnorm]; field_simp
  · have hk_norm : ‖k‖ ^ 2 = ‖kPar‖ ^ 2 + ‖kPerp‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, horth]; ring
    rw [hnorm]; field_simp

/-- **Sequential-edit key drift vanishes iff the second edit is inert or orthogonal to the key.**
For `w₂ = w₁ + α₂ • u₂`, `⟨w₂,k₁⟩ = ⟨w₁,k₁⟩ ↔ α₂ = 0 ∨ ⟨u₂,k₁⟩ = 0`. -/
theorem seq_edit_zero_drift_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w₁ u₂ k₁ : E) (α₂ : ℝ) :
    @inner ℝ E _ (w₁ + α₂ • u₂) k₁ = @inner ℝ E _ w₁ k₁ ↔
      α₂ = 0 ∨ @inner ℝ E _ u₂ k₁ = 0 := by
  rw [inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  constructor
  · intro h; exact mul_eq_zero.mp (by linarith)
  · rintro (h | h) <;> simp [h]

/-- **Constrained uniqueness.**  Under the hypotheses of `null_proj_rank1_optimal`, any feasible `w'`
(preserving every `p j` and hitting `⟨w',k⟩ = v`) with `‖w' - w‖ ≤ ‖wStar - w‖` equals `wStar`. -/
theorem null_proj_rank1_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w k kPar kPerp : E) (p : Fin m → E) (c : Fin m → ℝ) (v : ℝ)
    (hsplit : k = kPar + kPerp) (hpar : kPar = ∑ j : Fin m, c j • p j)
    (hnull : ∀ j : Fin m, @inner ℝ E _ kPerp (p j) = 0) (hkp : 0 < ‖kPerp‖ ^ 2)
    (w' : E) (hp : ∀ j, @inner ℝ E _ w' (p j) = @inner ℝ E _ w (p j))
    (hv : @inner ℝ E _ w' k = v)
    (hle : ‖w' - w‖ ≤ ‖w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp - w‖) :
    w' = w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp := by
  obtain ⟨_, _, hpy, _⟩ := null_proj_rank1_optimal w k kPar kPerp p c v hsplit hpar hnull hkp
  have h := hpy w' hp hv
  have h1 : ‖w' - w‖ ^ 2 ≤ ‖w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp - w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h2 : ‖w' - (w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w' - (w + ((v - @inner ℝ E _ w k) / ‖kPerp‖ ^ 2) • kPerp)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

end Formal.Stats.NullspaceEdit
