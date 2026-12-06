import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Assignment margins, LP integrality, dual certificates, and occlusion horizons

Contents (see `results/assignment-occlusion-barriers/PROOF.md`):
* `hungarian_zero_swap`, `hungarian_n_target_unique`: noise-margin uniqueness of the identity
  assignment (2 targets with a tie witness at `2r`; `n` targets, strict).
* `assignment_lp_integrality`: Birkhoff–von Neumann consequence: the doubly-stochastic LP relaxation
  of the assignment problem has an optimum at a permutation matrix (uses Mathlib's Birkhoff theorem).
* `assignment_dual_certificate`: Kuhn weak duality and complementary slackness.
* `gaussian_swap_bound`, `spectral_collision_sep`, `safe_occlusion_kmax`: elementary algebra
  (threshold inversions); the Gaussian tail itself is NOT derived here.
* `occludedVar_closed`, `safe_horizon_floor`, `blind_vs_abort`: the occlusion horizon derived from
  the variance recursion `P(k+1) = P(k) + Q`, with attainment of the floor horizon.
-/

namespace Formal.Stats.AssignOcclusion

/-- **Theorem 1 (Zero-Swap 2×2 Hungarian Assignment Margin & Sharpness Witness).**
(a) In any real inner product space `E`, if `‖z₁ - x₁‖ ≤ r`, `‖z₂ - x₂‖ ≤ r` (`r ≥ 0`), and
    `2 * r < ‖x₁ - x₂‖`, then `‖z₁ - x₁‖^2 + ‖z₂ - x₂‖^2 < ‖z₁ - x₂‖^2 + ‖z₂ - x₁‖^2`.
(b) Tie on `ℝ`: there exist `a₁ a₂ b₁ b₂` with `|a₁ - a₂| = 2 r` (the proof uses `a₁ = 0, a₂ = 2 r, b₁ = b₂ = r`) obeying
    `|b₁ - a₁| ≤ r`, `|b₂ - a₂| ≤ r`, and the cost tie `(b₁ - a₁)^2 + (b₂ - a₂)^2 = (b₁ - a₂)^2 + (b₂ - a₁)^2`. -/
theorem hungarian_zero_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ z₁ z₂ : E) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ‖z₁ - x₁‖ ≤ r) (h2 : ‖z₂ - x₂‖ ≤ r) :
    (2 * r < ‖x₁ - x₂‖ →
      ‖z₁ - x₁‖ ^ 2 + ‖z₂ - x₂‖ ^ 2 < ‖z₁ - x₂‖ ^ 2 + ‖z₂ - x₁‖ ^ 2) ∧
    (∃ a₁ a₂ b₁ b₂ : ℝ, |a₁ - a₂| = 2 * r ∧ |b₁ - a₁| ≤ r ∧ |b₂ - a₂| ≤ r ∧
      (b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2 = (b₁ - a₂) ^ 2 + (b₂ - a₁) ^ 2) := by
  constructor
  · intro hsep
    have hlt1 : r < ‖z₁ - x₂‖ := by
      have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - z₁‖ + ‖z₁ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub x₁ z₁ x₂
      rw [norm_sub_rev x₁ z₁] at htri
      linarith
    have hlt2 : r < ‖z₂ - x₁‖ := by
      have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - z₂‖ + ‖z₂ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub x₁ z₂ x₂
      rw [norm_sub_rev x₁ z₂] at htri
      linarith
    have hsq1 : ‖z₁ - x₁‖ ^ 2 < ‖z₁ - x₂‖ ^ 2 := by nlinarith [norm_nonneg (z₁ - x₁)]
    have hsq2 : ‖z₂ - x₂‖ ^ 2 < ‖z₂ - x₁‖ ^ 2 := by nlinarith [norm_nonneg (z₂ - x₂)]
    linarith
  · refine ⟨0, 2 * r, r, r, ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) - 2 * r = -(2 * r) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    · simp [abs_of_nonneg hr]
    · have : r - 2 * r = -r := by ring
      rw [this, abs_neg, abs_of_nonneg hr]
    · ring

/-- **Theorem 2 (Inversion of a Chernoff-form expression; no Gaussian tail is derived).**
For separation `Δ > 0`, noise scale `σ > 0`, and target level `δ ∈ (0, 1 / 2]`:
`(1 / 2) * exp(-Δ^2 / (8 * σ^2)) ≤ δ ↔ √(8 * ln(1 / (2 * δ))) ≤ Δ / σ`. -/
theorem gaussian_swap_bound {Δ σ δ : ℝ}
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.exp (-(Δ ^ 2) / (8 * σ ^ 2)) ≤ δ ↔
      Real.sqrt (8 * Real.log (1 / (2 * δ))) ≤ Δ / σ := by
  have h2δ : 0 < 2 * δ := by linarith
  have hinv_ge1 : 1 ≤ 1 / (2 * δ) := by rw [le_div_iff₀ h2δ]; linarith
  have hlog_nn : 0 ≤ Real.log (1 / (2 * δ)) := Real.log_nonneg hinv_ge1
  have h8log_nn : 0 ≤ 8 * Real.log (1 / (2 * δ)) := by linarith
  have hΔσ_nn : 0 ≤ Δ / σ := div_nonneg (le_of_lt hΔ) (le_of_lt hσ)
  constructor
  · intro hbound
    have hexp_le : Real.exp (-(Δ ^ 2) / (8 * σ ^ 2)) ≤ 2 * δ := by linarith
    have hlog_le : -(Δ ^ 2) / (8 * σ ^ 2) ≤ Real.log (2 * δ) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h1
    have hlog_inv : Real.log (1 / (2 * δ)) = -Real.log (2 * δ) := by
      rw [one_div, Real.log_inv]
    have hsq_le : 8 * Real.log (1 / (2 * δ)) ≤ (Δ / σ) ^ 2 := by
      rw [hlog_inv]
      have h8σ : 0 < 8 * σ ^ 2 := by positivity
      have hmul : -(Δ ^ 2) ≤ Real.log (2 * δ) * (8 * σ ^ 2) := (div_le_iff₀ h8σ).mp hlog_le
      have hdiv : -Real.log (2 * δ) * 8 ≤ Δ ^ 2 / σ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hσ 2)]; linarith
      have hrhs : Δ ^ 2 / σ ^ 2 = (Δ / σ) ^ 2 := by ring
      linarith
    calc Real.sqrt (8 * Real.log (1 / (2 * δ))) ≤ Real.sqrt ((Δ / σ) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Δ / σ := Real.sqrt_sq hΔσ_nn
  · intro hsqrt
    have hsq_le : 8 * Real.log (1 / (2 * δ)) ≤ (Δ / σ) ^ 2 := by
      have h1 : Real.sqrt (8 * Real.log (1 / (2 * δ))) ^ 2 ≤ (Δ / σ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt h8log_nn] at h1
    have hlog_inv : Real.log (1 / (2 * δ)) = -Real.log (2 * δ) := by
      rw [one_div, Real.log_inv]
    have hlog_le : -(Δ ^ 2) / (8 * σ ^ 2) ≤ Real.log (2 * δ) := by
      rw [hlog_inv] at hsq_le
      have h8σ : 0 < 8 * σ ^ 2 := by positivity
      rw [div_le_iff₀ h8σ]
      have hrhs : (Δ / σ) ^ 2 * σ ^ 2 = Δ ^ 2 := by field_simp [ne_of_gt hσ]
      have hmul : 8 * (-Real.log (2 * δ)) * σ ^ 2 ≤ (Δ / σ) ^ 2 * σ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_le (sq_nonneg σ)
      linarith
    have hexp_le : Real.exp (-(Δ ^ 2) / (8 * σ ^ 2)) ≤ 2 * δ := by
      calc Real.exp (-(Δ ^ 2) / (8 * σ ^ 2)) ≤ Real.exp (Real.log (2 * δ)) :=
            Real.exp_le_exp.mpr hlog_le
        _ = 2 * δ := Real.exp_log h2δ
    linarith

/-- **Theorem 3 (Spectral-Feature Disambiguation Margin Through Terminal Collision).**
Augmenting spatial Mahalanobis distance `Δ / σ` with an orthogonal spectral feature separated by
`Δ_f > 0` (noise `σ_f > 0`) preserves strictly positive joint Mahalanobis separation
`0 < Δ_f / σ_f ≤ √((Δ / σ)^2 + (Δ_f / σ_f)^2)` for EVERY `Δ : ℝ` (including collision `Δ = 0`). -/
theorem spectral_collision_sep {Δ σ Δf σf : ℝ} (hΔf : 0 < Δf) (hσf : 0 < σf) :
    0 < Δf / σf ∧
      Δf / σf ≤ Real.sqrt ((Δ / σ) ^ 2 + (Δf / σf) ^ 2) ∧
      Real.sqrt ((0 / σ) ^ 2 + (Δf / σf) ^ 2) = Δf / σf := by
  have hf_pos : 0 < Δf / σf := div_pos hΔf hσf
  refine ⟨hf_pos, ?_, ?_⟩
  · calc Δf / σf = Real.sqrt ((Δf / σf) ^ 2) := (Real.sqrt_sq (le_of_lt hf_pos)).symm
      _ ≤ Real.sqrt ((Δ / σ) ^ 2 + (Δf / σf) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (Δ / σ)])
  · simp [Real.sqrt_sq (le_of_lt hf_pos)]

/-- **Theorem 4 (Exact Maximum Safe Occlusion Horizon).**
For initial variance `P₀ ≥ 0`, process noise `Q > 0`, capture radius `R_cap > 0`, confidence
multiplier `κ > 0`, and discrete occlusion steps `k : ℕ`:
`κ * √(P₀ + k * Q) ≤ R_cap ↔ (k : ℝ) ≤ ((R_cap / κ)^2 - P₀) / Q`. -/
theorem safe_occlusion_kmax {P₀ Q Rcap κ : ℝ} (hP : 0 ≤ P₀) (hQ : 0 < Q)
    (hR : 0 < Rcap) (hκ : 0 < κ) (k : ℕ) :
    κ * Real.sqrt (P₀ + (k : ℝ) * Q) ≤ Rcap ↔ (k : ℝ) ≤ ((Rcap / κ) ^ 2 - P₀) / Q := by
  have hvar : 0 ≤ P₀ + (k : ℝ) * Q := by positivity
  have hRκ : 0 ≤ Rcap / κ := div_nonneg (le_of_lt hR) (le_of_lt hκ)
  constructor
  · intro hle
    have hsqrt : Real.sqrt (P₀ + (k : ℝ) * Q) ≤ Rcap / κ := (le_div_iff₀ hκ).mpr (by linarith)
    have hsq : P₀ + (k : ℝ) * Q ≤ (Rcap / κ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt hvar] at h1
    rw [le_div_iff₀ hQ]; linarith
  · intro hk
    have hsq : P₀ + (k : ℝ) * Q ≤ (Rcap / κ) ^ 2 := by
      have h1 := (le_div_iff₀ hQ).mp hk
      linarith
    have hsqrt : Real.sqrt (P₀ + (k : ℝ) * Q) ≤ Rcap / κ := by
      calc Real.sqrt (P₀ + (k : ℝ) * Q) ≤ Real.sqrt ((Rcap / κ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Rcap / κ := Real.sqrt_sq hRκ
    have hmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hκ)
    have hrhs : κ * (Rcap / κ) = Rcap := mul_div_cancel₀ Rcap (ne_of_gt hκ)
    linarith

/-- **Theorem 1b (n-target uniqueness of the identity assignment).**
Let `x z : ι → E` (`ι` finite) with `‖z i - x i‖ ≤ r` for all `i` and pairwise separation
`2 r < ‖x i - x j‖` for `i ≠ j`. Then every permutation `σ ≠ 1` has strictly larger total squared
cost than the identity: `Σ ‖z i - x i‖² < Σ ‖z i - x (σ i)‖²`.
(For `|ι| = 2` the margin `2r` is sharp; see `hungarian_zero_swap`.) -/
theorem hungarian_n_target_unique {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x z : ι → E) {r : ℝ}
    (hr : 0 ≤ r) (hz : ∀ i, ‖z i - x i‖ ≤ r)
    (hsep : ∀ i j, i ≠ j → 2 * r < ‖x i - x j‖) (σ : Equiv.Perm ι) (hσ : σ ≠ 1) :
    ∑ i, ‖z i - x i‖ ^ 2 < ∑ i, ‖z i - x (σ i)‖ ^ 2 := by
  have hmoved : ∀ i, σ i ≠ i → ‖z i - x i‖ ^ 2 < ‖z i - x (σ i)‖ ^ 2 := by
    intro i hi
    have htri : ‖x i - x (σ i)‖ ≤ ‖x i - z i‖ + ‖z i - x (σ i)‖ :=
      norm_sub_le_norm_sub_add_norm_sub (x i) (z i) (x (σ i))
    rw [norm_sub_rev (x i) (z i)] at htri
    have hs := hsep i (σ i) (Ne.symm hi)
    have h1 : r < ‖z i - x (σ i)‖ := by linarith [hz i]
    nlinarith [norm_nonneg (z i - x i), hz i]
  obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : σ i = i
    · rw [hi]
    · exact (hmoved i hi).le
  · exact ⟨i₀, Finset.mem_univ _, hmoved i₀ hi₀⟩

open Matrix Finset in
/-- **Theorem 6 (LP integrality for the assignment problem, via Birkhoff–von Neumann).**
For every real cost matrix `C : Matrix n n ℝ` (`n` a finite type) there is a permutation `σ` such
that (a) its permutation matrix is doubly stochastic and its linear cost `⟨C, P_σ⟩` equals the
assignment cost `Σ C i (σ i)`, and (b) `Σ C i (σ i) ≤ ⟨C, M⟩` for EVERY doubly stochastic `M`.
Hence the optimum of the doubly-stochastic LP relaxation is attained at a permutation matrix, and
equals the minimum assignment cost. Uses Mathlib's `exists_eq_sum_perm_of_mem_doublyStochastic`
(Birkhoff 1946; von Neumann 1953). -/
theorem assignment_lp_integrality {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) :
    ∃ σ : Equiv.Perm n,
      σ.permMatrix ℝ ∈ doublyStochastic ℝ n ∧
      (∑ i, ∑ j, C i j * σ.permMatrix ℝ i j = ∑ i, C i (σ i)) ∧
      ∀ M ∈ doublyStochastic ℝ n, ∑ i, C i (σ i) ≤ ∑ i, ∑ j, C i j * M i j := by
  classical
  have hpm : ∀ τ : Equiv.Perm n,
      ∑ i, ∑ j, C i j * τ.permMatrix ℝ i j = ∑ i, C i (τ i) := by
    intro τ
    refine sum_congr rfl fun i _ => ?_
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Equiv.Perm n => ∑ i, C i (τ i)) Finset.univ_nonempty
  refine ⟨σ, permMatrix_mem_doublyStochastic, hpm σ, fun M hM => ?_⟩
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hMij : ∀ i j, M i j = ∑ τ : Equiv.Perm n, w τ * τ.permMatrix ℝ i j := by
    intro i j
    rw [← hwM]
    simp [Matrix.sum_apply]
  have hlin : ∑ i, ∑ j, C i j * M i j =
      ∑ τ : Equiv.Perm n, w τ * ∑ i, C i (τ i) := by
    have hCM : ∀ i j, C i j * M i j = ∑ τ : Equiv.Perm n, w τ * (C i j * τ.permMatrix ℝ i j) := by
      intro i j
      rw [hMij i j, Finset.mul_sum]
      exact sum_congr rfl fun τ _ => by ring
    calc ∑ i, ∑ j, C i j * M i j
        = ∑ i, ∑ j, ∑ τ : Equiv.Perm n, w τ * (C i j * τ.permMatrix ℝ i j) := by simp_rw [hCM]
      _ = ∑ i, ∑ τ : Equiv.Perm n, ∑ j, w τ * (C i j * τ.permMatrix ℝ i j) :=
          sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ τ : Equiv.Perm n, ∑ i, ∑ j, w τ * (C i j * τ.permMatrix ℝ i j) := Finset.sum_comm
      _ = ∑ τ : Equiv.Perm n, w τ * ∑ i, C i (τ i) := by
          refine sum_congr rfl fun τ _ => ?_
          rw [← hpm τ, Finset.mul_sum]
          exact sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hlin]
  calc ∑ i, C i (σ i) = (∑ τ : Equiv.Perm n, w τ) * ∑ i, C i (σ i) := by rw [hw1, one_mul]
    _ = ∑ τ : Equiv.Perm n, w τ * ∑ i, C i (σ i) := by rw [Finset.sum_mul]
    _ ≤ ∑ τ : Equiv.Perm n, w τ * ∑ i, C i (τ i) :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hσ τ (Finset.mem_univ _)) (hw0 τ)

open Finset in
/-- **Theorem 7 (Kuhn dual certificate / weak duality and complementary slackness).**
Let `C : ι → ι → ℝ` and potentials `u v : ι → ℝ` be dual feasible: `u i + v j ≤ C i j` for all
`i, j`. Then (a) every permutation has cost `≥ Σ u + Σ v`; (b) a permutation `σ` has cost exactly
`Σ u + Σ v` iff all its edges are tight, `C i (σ i) = u i + v (σ i)`; (c) any such tight `σ` is
an optimal assignment: `Σ C i (σ i) ≤ Σ C i (τ i)` for every permutation `τ`.
(Kuhn 1955, the optimality criterion of the Hungarian method.) -/
theorem assignment_dual_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ι → ℝ) (u v : ι → ℝ) (h : ∀ i j, u i + v j ≤ C i j) :
    (∀ σ : Equiv.Perm ι, ∑ i, u i + ∑ j, v j ≤ ∑ i, C i (σ i)) ∧
    (∀ σ : Equiv.Perm ι, ∑ i, C i (σ i) = ∑ i, u i + ∑ j, v j ↔
      ∀ i, C i (σ i) = u i + v (σ i)) ∧
    (∀ σ : Equiv.Perm ι, (∀ i, C i (σ i) = u i + v (σ i)) →
      ∀ τ : Equiv.Perm ι, ∑ i, C i (σ i) ≤ ∑ i, C i (τ i)) := by
  have hv : ∀ σ : Equiv.Perm ι, ∑ i, v (σ i) = ∑ j, v j := fun σ => Equiv.sum_comp σ v
  have hgap : ∀ σ : Equiv.Perm ι,
      ∑ i, C i (σ i) - (∑ i, u i + ∑ j, v j) = ∑ i, (C i (σ i) - (u i + v (σ i))) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv σ]
  have hnn : ∀ σ : Equiv.Perm ι, ∀ i, 0 ≤ C i (σ i) - (u i + v (σ i)) :=
    fun σ i => sub_nonneg.mpr (h i (σ i))
  have ha : ∀ σ : Equiv.Perm ι, ∑ i, u i + ∑ j, v j ≤ ∑ i, C i (σ i) := by
    intro σ
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hnn σ i)
    linarith [hgap σ]
  refine ⟨ha, fun σ => ?_, fun σ hσ τ => ?_⟩
  · constructor
    · intro heq i
      have h0 : ∑ i, (C i (σ i) - (u i + v (σ i))) = 0 := by rw [← hgap σ]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn σ i)).mp h0 i (Finset.mem_univ _)
      linarith
    · intro htight
      have h0 : ∑ i, (C i (σ i) - (u i + v (σ i))) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [htight i]; ring
      linarith [hgap σ]
  · have hs : ∑ i, C i (σ i) = ∑ i, u i + ∑ j, v j := by
      have h0 : ∑ i, (C i (σ i) - (u i + v (σ i))) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hσ i]; ring
      linarith [hgap σ]
    rw [hs]
    exact ha τ

/-- **Theorem 5a (occlusion variance recursion).** Model: during an occlusion no measurement
update occurs and the scalar state is a random walk, so the predicted variance obeys
`P(k+1) = P(k) + Q` (Kalman prediction step with `F = 1`). -/
def occludedVar (P₀ Q : ℝ) : ℕ → ℝ
  | 0 => P₀
  | k + 1 => occludedVar P₀ Q k + Q

/-- The recursion has the closed form `P(k) = P₀ + k Q`. -/
theorem occludedVar_closed (P₀ Q : ℝ) (k : ℕ) : occludedVar P₀ Q k = P₀ + (k : ℝ) * Q := by
  induction k with
  | zero => simp [occludedVar]
  | succ k ih => simp [occludedVar, ih]; ring

/-- **Theorem 4a (exact maximal safe occlusion horizon, with attainment).**
Under the recursion `occludedVar`, with `0 ≤ P₀ ≤ (R_cap/κ)²`, `Q > 0`, `κ, R_cap > 0`, put
`K = ⌊((R_cap/κ)² - P₀)/Q⌋₊`. Then for every `k : ℕ`, `κ √P(k) ≤ R_cap ↔ k ≤ K`; in particular
`K` is safe and `K + 1` is NOT safe (`R_cap < κ √P(K+1)`). -/
theorem safe_horizon_floor {P₀ Q Rcap κ : ℝ} (hP : 0 ≤ P₀) (hQ : 0 < Q) (hR : 0 < Rcap)
    (hκ : 0 < κ) (h0 : P₀ ≤ (Rcap / κ) ^ 2) :
    let K : ℕ := ⌊((Rcap / κ) ^ 2 - P₀) / Q⌋₊
    (∀ k : ℕ, κ * Real.sqrt (occludedVar P₀ Q k) ≤ Rcap ↔ k ≤ K) ∧
    κ * Real.sqrt (occludedVar P₀ Q K) ≤ Rcap ∧
    Rcap < κ * Real.sqrt (occludedVar P₀ Q (K + 1)) := by
  intro K
  have hx : 0 ≤ ((Rcap / κ) ^ 2 - P₀) / Q := div_nonneg (by linarith) hQ.le
  have hiff : ∀ k : ℕ, κ * Real.sqrt (occludedVar P₀ Q k) ≤ Rcap ↔ k ≤ K := by
    intro k
    rw [occludedVar_closed, safe_occlusion_kmax hP hQ hR hκ k]
    exact (Nat.le_floor_iff hx).symm
  refine ⟨hiff, (hiff K).mpr le_rfl, ?_⟩
  have := (hiff (K + 1))
  by_contra hcon
  push Not at hcon
  have := this.mp hcon
  omega

/-- **Theorem 5 (elementary corollary of `safe_horizon_floor`: penalty trigger and cost of blind continuation).**
Let `blindCost` be the cost of continuing blind for `k_go` steps: step energy `c` per step plus a
violation penalty `C` exactly when the occluded uncertainty envelope exceeds `R_cap` at step
`k_go` (a consequence of `occludedVar`, not an assumed flag). With `K` as in `safe_horizon_floor`:
(a) if `k_go ≤ K` there is no penalty: cost `= k_go c`;
(b) if `K < k_go` the penalty is incurred: cost `= k_go c + C`, which is strictly larger than any
    abort cost `a ≤ C`. -/
noncomputable def blindCost (P₀ Q Rcap κ c C : ℝ) (kgo : ℕ) : ℝ :=
  (kgo : ℝ) * c + if Rcap < κ * Real.sqrt (occludedVar P₀ Q kgo) then C else 0

theorem blind_vs_abort {P₀ Q Rcap κ c C a : ℝ} (hP : 0 ≤ P₀) (hQ : 0 < Q) (hR : 0 < Rcap)
    (hκ : 0 < κ) (h0 : P₀ ≤ (Rcap / κ) ^ 2) (hc : 0 < c) (ha : a ≤ C)
    (kgo : ℕ) :
    let K : ℕ := ⌊((Rcap / κ) ^ 2 - P₀) / Q⌋₊
    (kgo ≤ K → blindCost P₀ Q Rcap κ c C kgo = (kgo : ℝ) * c) ∧
    (K < kgo → blindCost P₀ Q Rcap κ c C kgo = (kgo : ℝ) * c + C ∧
      a < blindCost P₀ Q Rcap κ c C kgo) := by
  intro K
  obtain ⟨hiff, -, -⟩ := safe_horizon_floor hP hQ hR hκ h0
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hsafe := (hiff kgo).mpr hk
    simp [blindCost, not_lt.mpr hsafe]
  · have hunsafe : ¬ κ * Real.sqrt (occludedVar P₀ Q kgo) ≤ Rcap := fun h =>
      absurd ((hiff kgo).mp h) (not_le.mpr hk)
    have hviol : Rcap < κ * Real.sqrt (occludedVar P₀ Q kgo) := not_le.mp hunsafe
    have hcost : blindCost P₀ Q Rcap κ c C kgo = (kgo : ℝ) * c + C := by
      simp [blindCost, hviol]
    refine ⟨hcost, ?_⟩
    have hk1 : (0 : ℝ) < (kgo : ℝ) := by exact_mod_cast (by omega : 0 < kgo)
    rw [hcost]
    nlinarith [mul_pos hk1 hc]

end Formal.Stats.AssignOcclusion
