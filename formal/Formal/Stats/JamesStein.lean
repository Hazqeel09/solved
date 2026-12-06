import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Gaussian Shrinkage Estimation: Stein's Lemma and the James-Stein Risk Identity

Lean 4 / Mathlib results in the Gaussian location model `X ∼ N(θ, v I_d)`:

* **Stein's lemma** in one dimension (`stein_lemma`): for `g` differentiable with the stated
  integrability, `E[(X - θ) g(X)] = v E[g'(X)]`; proved by integration by parts against the
  Gaussian density (Stein 1981).
* The exact Gaussian risk of the shrinkage estimator `(1 - α) X + α μ₀` (`eb_shrink_gaussian_risk`).
* The **James-Stein risk identity** `R(θ) = d v - (d-2)² v² E[1/‖X‖²]` for
  `δ(x) = (1 - (d-2) v / ‖x‖²) x`, **conditional** on the multivariate Stein identity for
  `g_i(x) = x_i / ‖x‖²` and on integrability of `1/‖x‖²` (`js_risk_identity`); these two
  hypotheses are *not* proved here (James and Stein 1961; Stein 1981).  Strict dominance of the
  maximum-likelihood estimator for `d ≥ 3` follows when `E[1/‖X‖²] > 0` (`js_dominates_mle_of_stein`).
* Scalar closed-form facts on empirical-Bayes shrinkage, smoothed target encoding and hierarchical
  variance pooling.

Primary sources: Stein (1956), James and Stein (1961), Baranchik (1964), Stein (1981),
Efron and Morris (1975).
-/

namespace Formal.Stats.JamesStein

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Scalar closed forms -/

/-- (Closed-form empirical-Bayes shrinkage risk):
For noise variance `σ2 > 0` and prior offset `d = θ - μ0`, shrinkage MSE
`R(α) = (1 - α)^2 σ2 + α^2 d^2` is uniquely minimized at `α* = σ2 / (σ2 + d^2)`
with risk `σ2 d^2 / (σ2 + d^2) < σ2` (the risk at the oracle `α*`, which depends on `θ`, is below the MLE risk `σ2`; this is not decision-theoretic dominance). -/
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


/-- (Smoothed Empirical-Bayes Target-Encoding Optimality):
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

/-- (Hierarchical Precision-Weighted Posterior Variance Dominance):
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


/-! ### Moments of the Gaussian -/

theorem gauss_integrable_sq (θ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x - θ) ^ 2) (gaussianReal θ v) := by
  have h : MemLp (fun x : ℝ => x - θ) 2 (gaussianReal θ v) := by
    exact (memLp_id_gaussianReal (μ := θ) (v := v) 2).sub (memLp_const θ)
  simpa using h.integrable_sq

theorem gauss_integrable (θ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x - θ) (gaussianReal θ v) := by
  exact ((memLp_id_gaussianReal (μ := θ) (v := v) 1).integrable (by simp)).sub (integrable_const θ)

theorem gauss_centered_mean (θ : ℝ) (v : ℝ≥0) : ∫ x, (x - θ) ∂gaussianReal θ v = 0 := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal θ v) :=
    (memLp_id_gaussianReal (μ := θ) (v := v) 1).integrable (by simp)
  rw [integral_sub hid (integrable_const θ)]
  simp

theorem gauss_centered_var (θ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - θ) ^ 2 ∂gaussianReal θ v = v := by
  have h := variance_id_gaussianReal (μ := θ) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

/-- Exact risk of the shrinkage estimator `δ(X) = (1 - α) X + α μ₀`, `X ∼ N(θ, v)`:
`E (δ(X) - θ)² = (1 - α)² v + α² (θ - μ₀)²`.  This is the quantity minimized in
`emp_bayes_opt_shrink` (`R α` there equals this risk with `d = θ - μ₀`). -/
theorem eb_shrink_gaussian_risk (θ μ₀ α : ℝ) (v : ℝ≥0) :
    ∫ x, ((1 - α) * x + α * μ₀ - θ) ^ 2 ∂gaussianReal θ v =
      (1 - α) ^ 2 * v + α ^ 2 * (θ - μ₀) ^ 2 := by
  have hpt : ∀ x : ℝ, ((1 - α) * x + α * μ₀ - θ) ^ 2 =
      (1 - α) ^ 2 * (x - θ) ^ 2 + (2 * (1 - α) * α * (μ₀ - θ)) * (x - θ) + α ^ 2 * (μ₀ - θ) ^ 2 := by
    intro x; ring
  simp_rw [hpt]
  have i1 := (gauss_integrable_sq θ v).const_mul ((1 - α) ^ 2)
  have i2 := (gauss_integrable θ v).const_mul (2 * (1 - α) * α * (μ₀ - θ))
  rw [integral_add (f := fun x => (1 - α) ^ 2 * (x - θ) ^ 2 + 2 * (1 - α) * α * (μ₀ - θ) * (x - θ))
    (g := fun _ => α ^ 2 * (μ₀ - θ) ^ 2) (i1.add i2) (integrable_const _),
    integral_add (f := fun x => (1 - α) ^ 2 * (x - θ) ^ 2)
      (g := fun x => 2 * (1 - α) * α * (μ₀ - θ) * (x - θ)) i1 i2,
    integral_const_mul, integral_const_mul, gauss_centered_var, gauss_centered_mean, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  ring

/-! ### Stein's lemma -/

/-- The Gaussian density has derivative `-(x - θ)/v · φ(x)`. -/
theorem hasDerivAt_gaussianPDFReal (θ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal θ v) (-((x - θ) / v) * gaussianPDFReal θ v x) x := by
  have hvr : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun x : ℝ => -(x - θ) ^ 2 / (2 * v)) (-((x - θ) / v)) x := by
    have hq : HasDerivAt (fun x : ℝ => (x - θ) ^ 2) (2 * (x - θ)) x := by
      have := (hasDerivAt_pow 2 (x - θ)).comp x ((hasDerivAt_id x).sub_const θ)
      convert this using 1 <;> first | rfl | norm_num
    exact (hq.neg.div_const (2 * (v : ℝ))).congr_deriv (by field_simp)
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * v))⁻¹
  rw [gaussianPDFReal_def]
  convert h2 using 1
  ring

/-- **Stein's lemma** (Stein 1981) for `X ∼ N(θ, v)`, `v > 0`.  If `g` has derivative
`g'` everywhere and `φ g`, `φ g'`, `φ (x - θ) g` are Lebesgue-integrable (`φ` the Gaussian
density, i.e. `g`, `g'`, `(x - θ) g` are integrable for `N(θ, v)`), then
`E[(X - θ) g(X)] = v E[g'(X)]`. -/
theorem stein_lemma (θ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (h1 : Integrable fun x => gaussianPDFReal θ v x * g x)
    (h2 : Integrable fun x => gaussianPDFReal θ v x * g' x)
    (h3 : Integrable fun x => gaussianPDFReal θ v x * ((x - θ) * g x)) :
    ∫ x, (x - θ) * g x ∂gaussianReal θ v = v * ∫ x, g' x ∂gaussianReal θ v := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  set φ := gaussianPDFReal θ v with hφ
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (u' := g') (v := φ) (v' := fun x => -((x - θ) / v) * φ x)
    (fun x _ => hg x) (fun x _ => hasDerivAt_gaussianPDFReal θ v hv x)
    (by
      have := h3.const_mul (-(1 / (v : ℝ)))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      field_simp)
    (h2.congr (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, mul_comm]))
    (h1.congr (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, mul_comm]))
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, ← hφ]
  have e1 : ∫ x, g x * (-((x - θ) / v) * φ x) = -(1 / (v : ℝ)) * ∫ x, φ x * ((x - θ) * g x) := by
    rw [← integral_const_mul]
    congr 1; ext x; field_simp
  have e2 : ∫ x, g' x * φ x = ∫ x, φ x * g' x := by congr 1; ext x; ring
  rw [e1, e2] at hibp
  field_simp at hibp ⊢
  linarith


/-! ### Pointwise truncation of a negative shrinkage factor -/

/-- **Pointwise** fact behind positive-part estimators (it is *not* Baranchik's theorem, which
compares risks): in a real inner product space, if the raw shrinkage factor `s` is negative,
`y ≠ 0` and `⟪y, θ⟫ ≥ 0`, then replacing `s` by `0` strictly lowers the squared error
`‖s • y - θ‖²`.  Baranchik (1964) proves the risk comparison of the positive-part and plain
James-Stein estimators; that is not formalized here. -/
theorem truncate_negative_shrinkage_pointwise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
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

/-! ### The James-Stein risk identity -/

/-- Squared Euclidean norm `‖x‖² = ∑ xᵢ²` on `Fin d → ℝ`. -/
def sqn {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sqn_eq_zero_imp {d : ℕ} {x : Fin d → ℝ} (h : sqn x = 0) (i : Fin d) : x i = 0 := by
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ x j ^ 2 := fun j _ => sq_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- Pointwise expansion of the squared error of `x ↦ (1 - c/‖x‖²) x` (valid at `x = 0` with
Lean's convention `1/0 = 0`). -/
theorem js_pointwise {d : ℕ} (c : ℝ) (x θ : Fin d → ℝ) :
    ∑ i, (x i - c / sqn x * x i - θ i) ^ 2 =
      ∑ i, (x i - θ i) ^ 2 - 2 * c * (∑ i, (x i - θ i) * (x i / sqn x)) + c ^ 2 * (1 / sqn x) := by
  by_cases hs : sqn x = 0
  · have hx : ∀ i, x i = 0 := sqn_eq_zero_imp hs
    simp [hx, hs]
  · have hterm : ∀ i, (x i - c / sqn x * x i - θ i) ^ 2 =
        (x i - θ i) ^ 2 - 2 * c * ((x i - θ i) * (x i / sqn x)) +
          c ^ 2 * (1 / sqn x) * (x i ^ 2 / sqn x) := by
      intro i; field_simp; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div]
    have : ∑ i, x i ^ 2 = sqn x := rfl
    rw [this, div_self hs]
    ring

/-- Pointwise divergence identity `∑ᵢ ∂ᵢ(xᵢ/‖x‖²) = (d - 2)/‖x‖²`, with
`∂ᵢ(xᵢ/‖x‖²) = 1/‖x‖² - 2xᵢ²/‖x‖⁴`. -/
theorem js_divergence_pointwise {d : ℕ} (x : Fin d → ℝ) :
    ∑ i, (1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) = ((d : ℝ) - 2) * (1 / sqn x) := by
  by_cases hs : sqn x = 0
  · simp [hs]
  · have : ∑ i, 2 * x i ^ 2 / (sqn x) ^ 2 = 2 / sqn x := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have h : ∑ i, x i ^ 2 = sqn x := rfl
      rw [h]
      field_simp
    rw [Finset.sum_sub_distrib, this]
    simp
    field_simp

/-- **James-Stein risk identity, conditional on the multivariate Stein identity.**
Let `P` be a probability measure on `ℝ^d` (intended: the law of `X ∼ N(θ, v I)`) with
`E‖X - θ‖² = d v`, `E[1/‖X‖²] < ∞`, and for each coordinate `i` the Stein identity
`E[(Xᵢ - θᵢ) Xᵢ/‖X‖²] = v E[1/‖X‖² - 2 Xᵢ²/‖X‖⁴]` (with the integrability of both sides).
Then for `δ(x) = (1 - (d-2) v/‖x‖²) x`,
`E‖δ(X) - θ‖² = d v - (d-2)² v² E[1/‖X‖²]`.
The hypotheses `hSt` are *assumed*, not proved (they hold for the Gaussian by Stein 1981). -/
theorem js_risk_identity {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (θ : Fin d → ℝ) (v : ℝ)
    (hsq : Integrable (fun x : Fin d → ℝ => ∑ i, (x i - θ i) ^ 2) P)
    (hvar : ∫ x, ∑ i, (x i - θ i) ^ 2 ∂P = d * v)
    (hinv : Integrable (fun x : Fin d → ℝ => 1 / sqn x) P)
    (hSt : ∀ i, Integrable (fun x : Fin d → ℝ => (x i - θ i) * (x i / sqn x)) P ∧
      Integrable (fun x : Fin d → ℝ => 1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) P ∧
      ∫ x, (x i - θ i) * (x i / sqn x) ∂P =
        v * ∫ x, (1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) ∂P) :
    ∫ x, ∑ i, (x i - ((d - 2) * v) / sqn x * x i - θ i) ^ 2 ∂P =
      d * v - ((d : ℝ) - 2) ^ 2 * v ^ 2 * ∫ x, 1 / sqn x ∂P := by
  set c : ℝ := ((d : ℝ) - 2) * v with hc
  have hB : Integrable (fun x : Fin d → ℝ => ∑ i, (x i - θ i) * (x i / sqn x)) P :=
    integrable_finsetSum _ fun i _ => (hSt i).1
  have hBint : ∫ x, ∑ i, (x i - θ i) * (x i / sqn x) ∂P = v * (((d : ℝ) - 2) * ∫ x, 1 / sqn x ∂P) := by
    rw [integral_finsetSum _ fun i _ => (hSt i).1]
    simp_rw [fun i => (hSt i).2.2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => (hSt i).2.1]
    simp_rw [js_divergence_pointwise]
    rw [integral_const_mul]
  have hexp : (fun x : Fin d → ℝ => ∑ i, (x i - c / sqn x * x i - θ i) ^ 2) = fun x =>
      ∑ i, (x i - θ i) ^ 2 - 2 * c * (∑ i, (x i - θ i) * (x i / sqn x)) + c ^ 2 * (1 / sqn x) := by
    ext x; exact js_pointwise c x θ
  rw [hexp, integral_add (f := fun x : Fin d → ℝ => ∑ i, (x i - θ i) ^ 2 - 2 * c * ∑ i, (x i - θ i) * (x i / sqn x))
    (g := fun x => c ^ 2 * (1 / sqn x)) (hsq.sub (hB.const_mul _)) (hinv.const_mul _),
    integral_sub hsq (hB.const_mul _), integral_const_mul, integral_const_mul, hvar, hBint]
  rw [hc]
  ring

/-- Strict dominance of the James-Stein estimator over the MLE `X` (whose risk is `d v`):
under the hypotheses of `js_risk_identity`, `d ≥ 3` and `E[1/‖X‖²] > 0`, the risk of
`(1 - (d-2) v/‖x‖²) x` is strictly smaller than `d v`.  (The case `d = 2` is trivial, since the estimator is then `X`; it is not an instance of this theorem, as `E[1/‖X‖²] = ∞` there.) -/
theorem js_dominates_mle_of_stein {d : ℕ} (hd : 3 ≤ d) (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (θ : Fin d → ℝ) (v : ℝ) (hv : 0 < v)
    (hsq : Integrable (fun x : Fin d → ℝ => ∑ i, (x i - θ i) ^ 2) P)
    (hvar : ∫ x, ∑ i, (x i - θ i) ^ 2 ∂P = d * v)
    (hinv : Integrable (fun x : Fin d → ℝ => 1 / sqn x) P)
    (hSt : ∀ i, Integrable (fun x : Fin d → ℝ => (x i - θ i) * (x i / sqn x)) P ∧
      Integrable (fun x : Fin d → ℝ => 1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) P ∧
      ∫ x, (x i - θ i) * (x i / sqn x) ∂P =
        v * ∫ x, (1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) ∂P)
    (hpos : 0 < ∫ x, 1 / sqn x ∂P) :
    ∫ x, ∑ i, (x i - ((d - 2) * v) / sqn x * x i - θ i) ^ 2 ∂P < d * v := by
  rw [js_risk_identity P θ v hsq hvar hinv hSt]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < ((d : ℝ) - 2) ^ 2 * v ^ 2 * ∫ x, 1 / sqn x ∂P := by
    have : 0 < (d : ℝ) - 2 := by linarith
    positivity
  linarith

/-- If `P` charges `{x ≠ 0}` and `1/‖x‖²` is `P`-integrable, then `E[1/‖X‖²] > 0`. -/
theorem integral_inv_sqn_pos {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (hinv : Integrable (fun x : Fin d → ℝ => 1 / sqn x) P)
    (hne : 0 < P {x | sqn x ≠ 0}) : 0 < ∫ x, 1 / sqn x ∂P := by
  have hnn : 0 ≤ fun x : Fin d → ℝ => 1 / sqn x := fun x =>
    one_div_nonneg.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg hnn hinv]
  have : Function.support (fun x : Fin d → ℝ => 1 / sqn x) = {x | sqn x ≠ 0} := by
    ext x; simp
  rwa [this]

/-! ### The Gaussian location model on `ℝ^d` -/

/-- The law of `X ∼ N(θ, v I_d)`: the product of `N(θᵢ, v)`. -/
noncomputable def gaussPi {d : ℕ} (θ : Fin d → ℝ) (v : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi fun i => gaussianReal (θ i) v

instance {d : ℕ} (θ : Fin d → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (gaussPi θ v) := by
  unfold gaussPi; infer_instance

/-- For `X ∼ N(θ, v I_d)`: `E‖X - θ‖² = d v` (and the integrand is integrable). -/
theorem gaussPi_sq_moment {d : ℕ} (θ : Fin d → ℝ) (v : ℝ≥0) :
    Integrable (fun x : Fin d → ℝ => ∑ i, (x i - θ i) ^ 2) (gaussPi θ v) ∧
      ∫ x, ∑ i, (x i - θ i) ^ 2 ∂gaussPi θ v = d * v := by
  have hi : ∀ i, Integrable (fun x : Fin d → ℝ => (x i - θ i) ^ 2) (gaussPi θ v) := fun i =>
    integrable_comp_eval (μ := fun i => gaussianReal (θ i) v) (f := fun t : ℝ => (t - θ i) ^ 2)
      (gauss_integrable_sq (θ i) v)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  have : ∀ i, ∫ x : Fin d → ℝ, (x i - θ i) ^ 2 ∂gaussPi θ v = v := by
    intro i
    have := integral_comp_eval (μ := fun i => gaussianReal (θ i) v)
      (f := fun t : ℝ => (t - θ i) ^ 2) (i := i)
      ((gauss_integrable_sq (θ i) v).aestronglyMeasurable)
    simpa [gaussPi, gauss_centered_var] using this
  simp [this]

/-- For `d ≥ 1`, `v > 0`, `X ∼ N(θ, v I_d)` is nonzero with positive probability (indeed a.s.). -/
theorem gaussPi_ne_zero_pos {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    0 < gaussPi θ v {x | sqn x ≠ 0} := by
  by_contra h
  have h0 : gaussPi θ v {x | sqn x ≠ 0} = 0 := by simpa using h
  have hz : gaussPi θ v {x | sqn x = 0} = 0 := by
    have hsub : {x : Fin d → ℝ | sqn x = 0} ⊆ {0} := by
      intro x hx
      funext i
      exact sqn_eq_zero_imp hx i
    refine measure_mono_null hsub ?_
    unfold gaussPi
    rw [Measure.pi_singleton]
    have hmem : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have := nullSingletonClass_gaussianReal (μ := θ ⟨0, hd⟩) hv
    exact Finset.prod_eq_zero hmem (measure_singleton _)
  have hall : gaussPi θ v Set.univ = 0 := by
    have : (Set.univ : Set (Fin d → ℝ)) ⊆ {x | sqn x ≠ 0} ∪ {x | sqn x = 0} := by
      intro x _; by_cases hx : sqn x = 0 <;> simp [hx]
    exact measure_mono_null this (measure_union_null h0 hz)
  simp at hall

/-- **James-Stein risk for the Gaussian location model, conditional on Stein's identity** for
`gᵢ(x) = xᵢ/‖x‖²`: for `X ∼ N(θ, v I_d)`, `d ≥ 3`, `v > 0`, and the multivariate Stein identity
hypotheses `hinv`, `hSt` (not proved here), the James-Stein estimator has risk
`d v - (d-2)² v² E[1/‖X‖²]`, strictly below the MLE risk `d v`. -/
theorem js_gaussian_dominates_of_stein {d : ℕ} (hd : 3 ≤ d) (θ : Fin d → ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hinv : Integrable (fun x : Fin d → ℝ => 1 / sqn x) (gaussPi θ v))
    (hSt : ∀ i, Integrable (fun x : Fin d → ℝ => (x i - θ i) * (x i / sqn x)) (gaussPi θ v) ∧
      Integrable (fun x : Fin d → ℝ => 1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) (gaussPi θ v) ∧
      ∫ x, (x i - θ i) * (x i / sqn x) ∂gaussPi θ v =
        (v : ℝ) * ∫ x, (1 / sqn x - 2 * x i ^ 2 / (sqn x) ^ 2) ∂gaussPi θ v) :
    (∫ x, ∑ i, (x i - ((d - 2) * (v : ℝ)) / sqn x * x i - θ i) ^ 2 ∂gaussPi θ v =
      d * (v : ℝ) - ((d : ℝ) - 2) ^ 2 * (v : ℝ) ^ 2 * ∫ x, 1 / sqn x ∂gaussPi θ v) ∧
    (∫ x, ∑ i, (x i - ((d - 2) * (v : ℝ)) / sqn x * x i - θ i) ^ 2 ∂gaussPi θ v <
      d * (v : ℝ)) := by
  obtain ⟨hsq, hvar⟩ := gaussPi_sq_moment θ v
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hpos := integral_inv_sqn_pos (gaussPi θ v) hinv
    (gaussPi_ne_zero_pos (by omega) θ v hv)
  exact ⟨js_risk_identity (gaussPi θ v) θ v hsq hvar hinv hSt,
    js_dominates_mle_of_stein hd (gaussPi θ v) θ v hvpos hsq hvar hinv hSt hpos⟩

end Formal.Stats.JamesStein
