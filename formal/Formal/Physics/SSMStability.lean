import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Structured State-Space Recurrences: Discretization Stability, BIBO Envelope, State-Dimension Bounds

Scalar-channel results (decay `λ > 0`, `A = -λ`) and complex-eigenvalue versions:
1. `zoh_vs_euler_stab`, `euler_stable_iff`: ZOH `exp(-λΔ) ∈ (0,1)`; Forward Euler `|1 - λΔ| < 1 ↔ λΔ < 2`.
2. `bilinear_tustin_stab`: `|(1 - λΔ/2)/(1 + λΔ/2)| < 1`.
   `zoh_complex_stab`, `tustin_complex_stab`: the same for complex `λ` with `Re λ < 0`.
3. `ssm_bibo_l1_gain`: for `h_{t+1} = a h_t + b u_t`, `|a| < 1`, `|u_t| ≤ U`, the envelope
   `|h_T| ≤ |a|^T |h_0| + |b| U (1 - |a|^T)/(1 - |a|)`; `ssm_bibo_attained`: equality for `a, b ≥ 0`,
   `h_0 ≥ 0`, constant input `U`.
4. `ssm_memory_horizon`: `ε ≤ a^L → L ≤ ln(1/ε)/ln(1/a) ≤ ln(1/ε)/(1 - a)`.
5. Realization theory over `ℝ`, SISO linear SSM `x_t = A x_{t-1} + b u_t`, `y_t = c·x_t`, `x_0 = 0`:
   `ssm_hankel_rank_le_state_dim` (Hankel rank `≤ N`), `ssm_delay_kernel_state_dim` (a delay kernel of
   lag `k0` needs `N ≥ k0 + 1`), `ssm_recall_not_injective` (`L > N` inputs cannot all be recovered
   from an `N`-dimensional state).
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

/-- **Forward-Euler stability region (scalar).** For `x = λ Δ > 0`, `|1 - x| < 1 ↔ x < 2`;
so Forward Euler is stable exactly when `λ Δ < 2` and `|1 - λ Δ| ≥ 1` otherwise
(`|1 - λΔ| = 1` at `λΔ = 2` is marginal, not asymptotically stable). -/
theorem euler_stable_iff {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : 0 < Δ) :
    |1 - lam * Δ| < 1 ↔ lam * Δ < 2 := by
  have hprod : 0 < lam * Δ := mul_pos hlam hΔ
  rw [abs_lt]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith

/-- **Complex ZOH stability.** For `Δ > 0` and a continuous-time eigenvalue `λ` with `Re λ < 0`,
the zero-order-hold factor `exp (Δ λ)` has modulus `exp (Δ Re λ) < 1`. -/
theorem zoh_complex_stab {lam : ℂ} {Δ : ℝ} (hlam : lam.re < 0) (hΔ : 0 < Δ) :
    ‖Complex.exp (Δ * lam)‖ < 1 := by
  rw [Complex.norm_exp]
  have : ((Δ : ℂ) * lam).re = Δ * lam.re := by simp
  rw [this]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hΔ hlam)

/-- **Complex bilinear (Tustin) A-stability, the discretization used by S4.** For `Δ > 0` and
`Re λ < 0`, `‖(1 + Δ λ / 2) / (1 - Δ λ / 2)‖ < 1`. -/
theorem tustin_complex_stab {lam : ℂ} {Δ : ℝ} (hlam : lam.re < 0) (hΔ : 0 < Δ) :
    ‖(1 + (Δ : ℂ) * lam / 2) / (1 - (Δ : ℂ) * lam / 2)‖ < 1 := by
  set z : ℂ := (Δ : ℂ) * lam / 2 with hz
  have hre : z.re < 0 := by
    rw [hz]; simp; nlinarith
  have hden : 0 < ‖1 - z‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [norm_div, div_lt_one hden]
  have hsq : ‖1 + z‖ ^ 2 < ‖1 - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith [hre]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- **Attainment in the BIBO envelope.** For `0 ≤ a < 1`, `0 ≤ b`, `0 ≤ U`, `0 ≤ h 0` and the
constant input `u t = U`, the finite-horizon bound of `ssm_bibo_l1_gain` holds with equality:
`h T = a^T h 0 + b U (1 - a^T) / (1 - a)`. -/
theorem ssm_bibo_attained (h u : ℕ → ℝ) {a b U : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hU : 0 ≤ U) (h0 : 0 ≤ h 0)
    (hdyn : ∀ t : ℕ, h (t + 1) = a * h t + b * u t)
    (hu : ∀ t : ℕ, u t = U) (T : ℕ) :
    |h T| = |a| ^ T * |h 0| + |b| * U * (1 - |a| ^ T) / (1 - |a|) := by
  have h1m : (1 : ℝ) - a ≠ 0 := by linarith
  rw [abs_of_nonneg ha0, abs_of_nonneg hb, abs_of_nonneg h0]
  have hform : ∀ t : ℕ, h t = a ^ t * h 0 + b * U * (1 - a ^ t) / (1 - a) := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      rw [hdyn m, hu m, ih]
      field_simp
      ring
  have hnn : 0 ≤ h T := by
    rw [hform T]
    have : 0 ≤ 1 - a ^ T := by
      have := pow_le_one₀ ha0 ha1.le (n := T); linarith
    positivity
  rw [abs_of_nonneg hnn]
  exact hform T

section Realization

open Matrix

/-- Markov parameter `h_k = c ⬝ᵥ (A^k *ᵥ b)` of the single-input single-output linear SSM
`x_t = A x_{t-1} + b u_t`, `y_t = c ⬝ᵥ x_t`, `x_0 = 0` (S4 convention): the output `k` steps after a
unit input impulse, so `y_t = ∑_k h_k u_{t-k}`. A pure delay `y_t = u_{t-k0}` has `h_k = [k = k0]`. -/
def markov {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b c : Fin N → ℝ) (k : ℕ) : ℝ :=
  c ⬝ᵥ ((A ^ k) *ᵥ b)

/-- The `m × n` Hankel matrix `H i j = h_{i+j}` of the Markov parameters. -/
def hankel {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b c : Fin N → ℝ) (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => markov A b c (i.val + j.val)

/-- Observability matrix with rows `c ᵥ* A^i`. -/
def obsMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i l => (c ᵥ* (A ^ i.val)) l

/-- Controllability matrix with columns `A^j *ᵥ b`. -/
def ctrlMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun l j => ((A ^ j.val) *ᵥ b) l

/-- **Hankel factorization.** `hankel A b c m n = obsMat A c m * ctrlMat A b n`. -/
theorem hankel_eq_obs_mul_ctrl {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b c : Fin N → ℝ)
    (m n : ℕ) : hankel A b c m n = obsMat A c m * ctrlMat A b n := by
  ext i j
  simp only [hankel, obsMat, ctrlMat, markov, Matrix.of_apply, Matrix.mul_apply]
  have : (∑ l : Fin N, (c ᵥ* A ^ i.val) l * (A ^ j.val *ᵥ b) l) =
      (c ᵥ* A ^ i.val) ⬝ᵥ (A ^ j.val *ᵥ b) := rfl
  rw [this, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← pow_add]

/-- **Rank bound (easy direction of Ho–Kalman realization theory).** The Hankel matrix of the impulse response of
an `N`-dimensional linear SSM has rank at most `N`, for every size `m × n`. -/
theorem ssm_hankel_rank_le_state_dim {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b c : Fin N → ℝ)
    (m n : ℕ) : (hankel A b c m n).rank ≤ N := by
  rw [hankel_eq_obs_mul_ctrl]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- **Delay-kernel lower bound.** If an `N`-dimensional linear SSM has impulse response
`h_k = 1` for `k = k0` and `h_k = 0` for the other `k ≤ 2 k0`, then `k0 + 1 ≤ N`.
(The Hankel block `[h_{i+j}]_{i,j ≤ k0}` is the anti-identity, of rank `k0 + 1`.) -/
theorem ssm_delay_kernel_state_dim {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b c : Fin N → ℝ)
    (k0 : ℕ) (hres : ∀ k : ℕ, k ≤ 2 * k0 → markov A b c k = if k = k0 then 1 else 0) :
    k0 + 1 ≤ N := by
  have hH : hankel A b c (k0 + 1) (k0 + 1) =
      (1 : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℝ).submatrix (⇑(Fin.revPerm : Equiv.Perm (Fin (k0 + 1))))
        (⇑(Equiv.refl (Fin (k0 + 1)))) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    rw [hankel, Matrix.of_apply, hres _ (by omega), Matrix.submatrix_apply, Matrix.one_apply]
    simp only [Fin.revPerm_apply, Equiv.refl_apply, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | omega
  have := ssm_hankel_rank_le_state_dim A b c (k0 + 1) (k0 + 1)
  rw [hH, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_fin] at this
  exact this

/-- **State recall bottleneck (non-injectivity).** For an `N`-dimensional linear SSM and an input
window of length `L > N`, the linear map `u ↦ ∑_j u_j A^j b` (the state `x_L` reached from the
zero state when `u_j` is the input `j` steps before the end) has a nonzero input `u` that it maps to the zero state: the state cannot determine the
`L` inputs, so no decoder (linear or not) recovers all of them from the state. -/
theorem ssm_recall_not_injective {N L : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hNL : N < L) : ∃ u : Fin L → ℝ, u ≠ 0 ∧ (ctrlMat A b L) *ᵥ u = 0 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (ctrlMat A b L)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hNL)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hker
  exact ⟨u, hu0, by simpa using hu⟩

end Realization

end Formal.Physics.SSMStability
