import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Structured State-Space Recurrence Stability, BIBO Gain, Memory Horizon, and Rank Bottlenecks

Five exact discrete-time state-space-model (SSM) stability and capacity theorems:
1. `zoh_vs_euler_stab`: For continuous decay `λ > 0` and step `Δ > 0`, Zero-Order Hold
   `ā = exp(-λ Δ)` unconditionally stays in `(0, 1)`, whereas Forward Euler `1 - λ Δ`
   destabilizes (`|1 - λ Δ| ≥ 1`) whenever `2 ≤ λ Δ`.
2. `bilinear_tustin_stab`: Bilinear (Tustin) discretization `(1 - λ Δ / 2) / (1 + λ Δ / 2)`
   strictly satisfies `|ā| < 1` for EVERY `λ > 0, Δ > 0` (unconditional A-stability).
3. `ssm_bibo_l1_gain`: For linear recurrence `h_{t+1} = a h_t + b u_t` with `|a| < 1` and
   bounded input `|u_t| ≤ U`, exact impulse-response `L¹` norm `|b| * (1 - |a|^T) / (1 - |a|)`
   gives universal BIBO envelope `|h_T| ≤ |a|^T |h_0| + |b| U / (1 - |a|)`.
4. `ssm_memory_horizon`: For decay factor `a ∈ (0, 1)` and retention floor `ε ∈ (0, 1)`,
   maintaining `ε ≤ a^L` caps horizon at `L ≤ ln(1 / ε) / ln(1 / a) ≤ ln(1 / ε) / (1 - a)`.
5. `ssm_state_rank_floor`: Compressing `L` unit-energy orthonormal input modes into `N ≤ L`
   retained modes (zeroing `L - N` modes) incurs exact squared recall error `(L - N : ℝ)`.
-/

namespace Formal.Physics.SSMStability

open scoped BigOperators

/-- **Theorem 1 (ZOH Unconditional Stability vs. Forward Euler `λ Δ ≥ 2` Instability).**
For decay rate `λ > 0` and step size `Δ > 0`:
(a) Zero-Order Hold `exp(-λ * Δ)` lies strictly in `(0, 1)` for all `λ, Δ > 0`;
(b) Forward Euler `1 - λ * Δ` obeys `|1 - λ * Δ| ≥ 1` whenever `2 ≤ λ * Δ`. -/
theorem zoh_vs_euler_stab {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : 0 < Δ) :
    0 < Real.exp (-(lam * Δ)) ∧ Real.exp (-(lam * Δ)) < 1 ∧
      (2 ≤ lam * Δ → 1 ≤ |1 - lam * Δ|) := by
  have hprod : 0 < lam * Δ := mul_pos hlam hΔ
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro hge
  rw [abs_of_nonpos (by linarith)]; linarith

/-- **Theorem 2 (Bilinear / Tustin Discretization Unconditional A-Stability).**
For EVERY `λ > 0` and `Δ > 0`, `|(1 - λ * Δ / 2) / (1 + λ * Δ / 2)| < 1`. -/
theorem bilinear_tustin_stab {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : 0 < Δ) :
    |(1 - lam * Δ / 2) / (1 + lam * Δ / 2)| < 1 := by
  have hprod : 0 < lam * Δ := mul_pos hlam hΔ
  have hden : 0 < 1 + lam * Δ / 2 := by linarith
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- **Theorem 3 (Scalar SSM Exact Impulse-Response `L¹` BIBO Gain Envelope).**
For recurrence `h (t + 1) = a * h t + b * u t` with `|a| < 1` and bounded inputs `∀ t, |u t| ≤ U`
(`0 ≤ U`): for every `T : ℕ`,
`|h T| ≤ |a|^T * |h 0| + |b| * U * (1 - |a|^T) / (1 - |a|) ≤ |a|^T * |h 0| + |b| * U / (1 - |a|)`. -/
theorem ssm_bibo_l1_gain (h u : ℕ → ℝ) {a b U : ℝ}
    (ha : |a| < 1) (hU : 0 ≤ U)
    (hdyn : ∀ t : ℕ, h (t + 1) = a * h t + b * u t)
    (hu : ∀ t : ℕ, |u t| ≤ U) (T : ℕ) :
    |h T| ≤ |a| ^ T * |h 0| + |b| * U * (1 - |a| ^ T) / (1 - |a|) ∧
      |a| ^ T * |h 0| + |b| * U * (1 - |a| ^ T) / (1 - |a|) ≤
        |a| ^ T * |h 0| + |b| * U / (1 - |a|) := by
  have h1m : 0 < 1 - |a| := sub_pos.mpr ha
  have h1m_ne : 1 - |a| ≠ 0 := ne_of_gt h1m
  have hind : ∀ t : ℕ, |h t| ≤ |a| ^ t * |h 0| + |b| * U * (1 - |a| ^ t) / (1 - |a|) := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      have hstep : |h (m + 1)| ≤ |a| * |h m| + |b| * U := by
        rw [hdyn m]
        calc |a * h m + b * u m| ≤ |a * h m| + |b * u m| := abs_add_le _ _
          _ = |a| * |h m| + |b| * |u m| := by rw [abs_mul, abs_mul]
          _ ≤ |a| * |h m| + |b| * U := by
              nlinarith [abs_nonneg b, hu m]
      have hmul : |a| * |h m| ≤ |a| * (|a| ^ m * |h 0| + |b| * U * (1 - |a| ^ m) / (1 - |a|)) :=
        mul_le_mul_of_nonneg_left ih (abs_nonneg a)
      have halg : |a| * (|a| ^ m * |h 0| + |b| * U * (1 - |a| ^ m) / (1 - |a|)) + |b| * U =
          |a| ^ (m + 1) * |h 0| + |b| * U * (1 - |a| ^ (m + 1)) / (1 - |a|) := by
        field_simp [h1m_ne]; ring
      linarith
  refine ⟨hind T, ?_⟩
  have hpow : 0 ≤ |a| ^ T := pow_nonneg (abs_nonneg a) T
  have hnum : |b| * U * (1 - |a| ^ T) ≤ |b| * U := by nlinarith [mul_nonneg (abs_nonneg b) hU]
  have hdiv : |b| * U * (1 - |a| ^ T) / (1 - |a|) ≤ |b| * U / (1 - |a|) :=
    div_le_div_of_nonneg_right hnum (le_of_lt h1m)
  linarith

/-- **Theorem 4 (SSM Exponential Memory-Horizon Decay Ceiling).**
For decay `a ∈ (0, 1)`, retention threshold `ε ∈ (0, 1)`, and lag `L : ℕ` with `ε ≤ a ^ L`:
`(L : ℝ) ≤ ln(1 / ε) / ln(1 / a)` and `ln(1 / ε) / ln(1 / a) ≤ ln(1 / ε) / (1 - a)`. -/
theorem ssm_memory_horizon {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {L : ℕ} (hret : ε ≤ a ^ L) :
    (L : ℝ) ≤ Real.log (1 / ε) / Real.log (1 / a) ∧
      Real.log (1 / ε) / Real.log (1 / a) ≤ Real.log (1 / ε) / (1 - a) := by
  have hlog_a_pos : 0 < Real.log (1 / a) := Real.log_pos (by rw [one_lt_div ha0]; linarith)
  have hlog_ε_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hinv_a : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
  have hinv_ε : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have h1 : (L : ℝ) ≤ Real.log (1 / ε) / Real.log (1 / a) := by
    rw [le_div_iff₀ hlog_a_pos]
    have hlog_le := Real.log_le_log hε0 hret
    rw [Real.log_pow] at hlog_le
    rw [hinv_a, hinv_ε]
    linarith
  have h2 : Real.log (1 / ε) / Real.log (1 / a) ≤ Real.log (1 / ε) / (1 - a) := by
    have hlb : 1 - a ≤ Real.log (1 / a) := by
      have h := Real.log_le_sub_one_of_pos ha0
      rw [hinv_a]; linarith
    exact div_le_div_of_nonneg_left (le_of_lt hlog_ε_pos) (sub_pos.mpr ha1) hlb
  exact ⟨h1, h2⟩

/-- **Theorem 5 (Fixed-Width Linear State Recall Bottleneck).**
Retaining `N ≤ L` out of `L` unit-energy orthonormal input modes (zeroing the remaining `L - N`
modes) incurs exact squared reconstruction error `∑ i : Fin L, (if i.val < N then 0 else 1) = L - N`. -/
theorem ssm_state_rank_floor {N L : ℕ} (_hNL : N ≤ L) :
    (∑ i : Fin L, if i.val < N then (0 : ℝ) else 1) = ((L - N : ℕ) : ℝ) := by
  have hfilt : (∑ i : Fin L, if i.val < N then (0 : ℝ) else 1) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin L => ¬ i.val < N), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hbi : (Finset.univ.filter (fun i : Fin L => ¬ i.val < N)).card = (Finset.Ico N L).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro b hb
      rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
      exact ⟨⟨b, h2⟩, by simp [h1], rfl⟩
  rw [hbi, Nat.card_Ico]

end Formal.Physics.SSMStability
