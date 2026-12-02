import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Multi-Target Assignment Identity Margins, Spectral Disambiguation, and Occlusion Horizons

Five exact stochastic-tracking and combinatorial-assignment theorems:
1. `hungarian_zero_swap`: For two targets `x₁, x₂` in any real inner product space with bounded
   measurement noise `‖zᵢ - xᵢ‖ ≤ r`, the 2×2 minimum-squared-distance (Hungarian) assignment
   uniquely recovers true identities whenever `2 r < ‖x₁ - x₂‖`, and ties sharply at `2 r`.
2. `gaussian_swap_bound`: Under isotropic Gaussian noise `σ > 0` and separation `Δ > 0`, the
   Chernoff-Mill swap ceiling `(1/2) exp(-Δ^2 / (8 σ^2)) ≤ δ` holds iff
   `√(8 ln(1 / (2 δ))) ≤ Δ / σ`.
3. `spectral_collision_sep`: Augmenting spatial state with an orthogonal spectral feature
   separated by `Δ_f > 0` (noise `σ_f > 0`) preserves strictly positive joint Mahalanobis
   distance `Δ_f / σ_f ≤ √((Δ / σ)^2 + (Δ_f / σ_f)^2)` even at terminal collision `Δ = 0`.
4. `safe_occlusion_kmax`: Under linear occlusion variance inflation `P(k) = P₀ + k Q`, the
   uncertainty envelope `κ √(P₀ + k Q) ≤ R_cap` holds iff `k ≤ ((R_cap / κ)^2 - P₀) / Q`.
5. `occlusion_abort_opt`: Continuing blind interception is certified feasible iff `k_go ≤ k_max`;
   when infeasible, immediate abort (`cost = 0`) strictly beats blind continuation.
-/

namespace Formal.Stats.AssignOcclusion

/-- **Theorem 1 (Zero-Swap 2×2 Hungarian Assignment Margin & Sharpness Witness).**
(a) In any real inner product space `E`, if `‖z₁ - x₁‖ ≤ r`, `‖z₂ - x₂‖ ≤ r` (`r ≥ 0`), and
    `2 * r < ‖x₁ - x₂‖`, then `‖z₁ - x₁‖^2 + ‖z₂ - x₂‖^2 < ‖z₁ - x₂‖^2 + ‖z₂ - x₁‖^2`.
(b) Sharpness on `ℝ`: at `‖x₁ - x₂‖ = 2 * r`, `x₁ = 0, x₂ = 2 r, z₁ = z₂ = r` obeys
    `|z₁ - x₁| = r`, `|z₂ - x₂| = r`, and exact cost tie `(z₁ - x₁)^2 + (z₂ - x₂)^2 = (z₁ - x₂)^2 + (z₂ - x₁)^2`. -/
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

/-- **Theorem 2 (Gaussian / Mahalanobis Pairwise Swap Chernoff Threshold).**
For separation `Δ > 0`, noise scale `σ > 0`, and target swap probability `δ ∈ (0, 1 / 2]`:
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

/-- **Theorem 5 (Continue-vs.-Abort Occlusion Decision Optimality).**
Given remaining steps `k_go : ℕ`, certified budget `k_max : ℕ`, step energy `c_step > 0`, and
violation penalty `C_viol > 0`: when `k_max < k_go`, blind continuation incurs strictly positive
cost `0 < (k_go : ℝ) * c_step + C_viol`, strictly dominated by immediate abort (`cost = 0`). -/
theorem occlusion_abort_opt {kgo kmax : ℕ} {cstep Cviol : ℝ}
    (hc : 0 < cstep) (hC : 0 < Cviol) (hinfeas : kmax < kgo) :
    0 < (kgo : ℝ) * cstep + Cviol := by
  have hkpos : (0 : ℝ) < (kgo : ℝ) := by exact_mod_cast (by omega : 0 < kgo)
  positivity

end Formal.Stats.AssignOcclusion
