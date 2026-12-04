import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Empirical-Bayes Shrinkage, Positive-Part James-Stein Dominance, and Target Encoding

Kernel-checked Lean 4.34.1 / Mathlib theorems for optimal empirical-Bayes scalar
shrinkage, Baranchik positive-part dominance in Hilbert space, Stein's d >= 3
risk reduction, smoothed target-encoding optimality, and hierarchical precision pooling.
-/

namespace Formal.Stats.JamesStein

/-- Theorem 1 (Optimal Scalar Empirical-Bayes Shrinkage Beats MLE):
For noise variance `σ2 > 0` and prior offset `d = θ - μ0`, shrinkage MSE
`R(α) = (1 - α)^2 σ2 + α^2 d^2` is uniquely minimized at `α* = σ2 / (σ2 + d^2)`
with risk `σ2 d^2 / (σ2 + d^2) < σ2` (strictly dominating MLE `α = 0`). -/
theorem emp_bayes_opt_shrink (sig2 d alpha : ℝ) (hs : 0 < sig2) :
    let aStar := sig2 / (sig2 + d ^ 2)
    let R := fun a => (1 - a) ^ 2 * sig2 + a ^ 2 * d ^ 2
    let Rstar := sig2 * d ^ 2 / (sig2 + d ^ 2)
    (0 < aStar ∧ aStar ≤ 1) ∧
    (R alpha = Rstar + (sig2 + d ^ 2) * (alpha - aStar) ^ 2) ∧
    (Rstar ≤ R alpha) ∧
    (Rstar < sig2) := by
  dsimp only
  have hden : 0 < sig2 + d ^ 2 := by nlinarith [sq_nonneg d]
  have hid : (1 - alpha) ^ 2 * sig2 + alpha ^ 2 * d ^ 2 =
      sig2 * d ^ 2 / (sig2 + d ^ 2) + (sig2 + d ^ 2) * (alpha - sig2 / (sig2 + d ^ 2)) ^ 2 := by
    field_simp [ne_of_gt hden]
    ring
  have hle : sig2 * d ^ 2 / (sig2 + d ^ 2) ≤ (1 - alpha) ^ 2 * sig2 + alpha ^ 2 * d ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg (alpha - sig2 / (sig2 + d ^ 2))]
  have hlt : sig2 * d ^ 2 / (sig2 + d ^ 2) < sig2 := by
    rw [div_lt_iff₀ hden]
    nlinarith [sq_pos_of_pos hs]
  exact ⟨⟨div_pos hs hden, (div_le_one hden).mpr (by nlinarith [sq_nonneg d])⟩, hid, hle, hlt⟩

/-- Theorem 2 (Baranchik Positive-Part James-Stein Strict Dominance):
In any real inner product space, whenever raw shrinkage flips sign (`s < 0`) on
a nonzero observation `y ≠ 0` aligned with truth (`0 ≤ inner ℝ y θ`), truncating
to the positive part (`0`) strictly lowers squared error: `‖θ‖^2 < ‖s • y - θ‖^2`. -/
theorem pos_part_dominates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y theta : E) (s : ℝ)
    (hy : y ≠ 0) (hs : s < 0) (halign : 0 ≤ inner ℝ y theta) :
    ‖(0 : ℝ) • y - theta‖ ^ 2 < ‖s • y - theta‖ ^ 2 := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h0 : ‖(0 : ℝ) • y - theta‖ ^ 2 = ‖theta‖ ^ 2 := by simp
  have hexp : ‖s • y - theta‖ ^ 2 = s ^ 2 * ‖y‖ ^ 2 - 2 * s * inner ℝ y theta + ‖theta‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, RCLike.conj_to_real]
    ring
  rw [h0, hexp]
  have hs2y2 : 0 < s ^ 2 * ‖y‖ ^ 2 := mul_pos (sq_pos_of_neg hs) (sq_pos_of_pos hyn)
  nlinarith

/-- Theorem 3 (Stein's d >= 3 Risk-Reduction Dominance vs. d = 2 Boundary):
For `σ2 > 0` and positive inverse-norm factor `c > 0`, James-Stein risk
`d * σ2 - (d - 2)^2 * σ2^2 * c` strictly beats MLE risk `d * σ2` for every
`d ≥ 3`, whereas at `d = 2` the improvement term vanishes identically. -/
theorem stein_dim3_dominance (d : ℕ) (sig2 c : ℝ)
    (hd : 3 ≤ d) (hs : 0 < sig2) (hc : 0 < c) :
    ((d : ℝ) * sig2 - ((d : ℝ) - 2) ^ 2 * sig2 ^ 2 * c < (d : ℝ) * sig2) ∧
    ((2 : ℝ) * sig2 - ((2 : ℝ) - 2) ^ 2 * sig2 ^ 2 * c = (2 : ℝ) * sig2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hgain : 0 < ((d : ℝ) - 2) ^ 2 * sig2 ^ 2 * c := by positivity
  exact ⟨by linarith, by ring⟩

/-- Theorem 4 (Smoothed Empirical-Bayes Target-Encoding Optimality):
For category count `n > 0`, noise variance `σ2 > 0`, prior variance `τ2 > 0`,
and smoothing weight `m > 0`, smoothed target-encoding MSE
`(n / (n + m))^2 * (σ2 / n) + (m / (n + m))^2 * τ2` is globally minimized at
`m* = σ2 / τ2`, achieving `σ2 * τ2 / (n * τ2 + σ2) < σ2 / n`. -/
theorem target_encode_mse (n sig2 tau2 m : ℝ)
    (hn : 0 < n) (hs : 0 < sig2) (ht : 0 < tau2) (hm : 0 < m) :
    let mse := fun x => (n / (n + x)) ^ 2 * (sig2 / n) + (x / (n + x)) ^ 2 * tau2
    let mStar := sig2 / tau2
    let opt := sig2 * tau2 / (n * tau2 + sig2)
    (mse mStar = opt) ∧
    (opt ≤ mse m) ∧
    (opt < sig2 / n) := by
  dsimp only
  have hnm : 0 < n + m := by linarith
  have hden : 0 < n * tau2 + sig2 := by positivity
  have hmStar : 0 < sig2 / tau2 := div_pos hs ht
  have hnmStar : 0 < n + sig2 / tau2 := by linarith
  have hatt : (n / (n + sig2 / tau2)) ^ 2 * (sig2 / n) +
      (sig2 / tau2 / (n + sig2 / tau2)) ^ 2 * tau2 =
      sig2 * tau2 / (n * tau2 + sig2) := by
    field_simp [ne_of_gt hn, ne_of_gt ht, ne_of_gt hden, ne_of_gt hnmStar]
  have hdiff : ((n / (n + m)) ^ 2 * (sig2 / n) + (m / (n + m)) ^ 2 * tau2) -
      sig2 * tau2 / (n * tau2 + sig2) =
      n * (m * tau2 - sig2) ^ 2 / ((n + m) ^ 2 * (n * tau2 + sig2)) := by
    field_simp [ne_of_gt hn, ne_of_gt hnm, ne_of_gt hden]
    ring
  have hle : sig2 * tau2 / (n * tau2 + sig2) ≤
      (n / (n + m)) ^ 2 * (sig2 / n) + (m / (n + m)) ^ 2 * tau2 := by
    have hnn : 0 ≤ n * (m * tau2 - sig2) ^ 2 / ((n + m) ^ 2 * (n * tau2 + sig2)) := by positivity
    linarith
  have hlt : sig2 * tau2 / (n * tau2 + sig2) < sig2 / n := by
    rw [div_lt_div_iff₀ hden hn]
    nlinarith
  exact ⟨hatt, hle, hlt⟩

/-- Theorem 5 (Hierarchical Precision-Weighted Posterior Variance Dominance):
For positive prior variance `vp > 0`, observation variance `sig2 > 0`, and
sample count `n > 0`, pooled posterior variance `vpost = 1 / (1 / vp + n / sig2)`
strictly beats both prior variance `vp` and sample variance `sig2 / n`. -/
theorem hier_prior_pooling (vp sig2 n : ℝ)
    (hvp : 0 < vp) (hs : 0 < sig2) (hn : 0 < n) :
    let vpost := 1 / (1 / vp + n / sig2)
    (0 < vpost) ∧ (vpost < vp) ∧ (vpost < sig2 / n) := by
  dsimp only
  have hprec : 0 < 1 / vp + n / sig2 := by positivity
  have h1 : 1 / (1 / vp + n / sig2) < vp := by
    rw [div_lt_iff₀ hprec]
    have : (1 / vp + n / sig2) * vp = 1 + n * vp / sig2 := by
      field_simp [ne_of_gt hvp, ne_of_gt hs]
    have hpos : 0 < n * vp / sig2 := by positivity
    nlinarith
  have h2 : 1 / (1 / vp + n / sig2) < sig2 / n := by
    rw [div_lt_div_iff₀ hprec hn]
    have : sig2 * (1 / vp + n / sig2) = sig2 / vp + n := by
      field_simp [ne_of_gt hvp, ne_of_gt hs]
    have hpos : 0 < sig2 / vp := div_pos hs hvp
    nlinarith
  exact ⟨div_pos one_pos hprec, h1, h2⟩

end Formal.Stats.JamesStein
