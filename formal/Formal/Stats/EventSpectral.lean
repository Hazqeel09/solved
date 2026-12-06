import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Event-stream spectral discrimination: aliasing, jitter attenuation, clutter

Signal-processing results on frame-based versus event-stream frequency measurement.
The sequential-testing (Wald) part of this entry lives in `Formal.Stats.WaldSequential`.
1. `nyquist_aliasing_wall`: real-cosine aliasing and folding identities for uniform sampling at
   rate `f_s`, with the strict lower alias `f_s - f_max` when `f_s / 2 < f_max < f_s`.
   `dft_alias_iff`: complex exponentials of integer frequencies `k, k'` agree on all sample
   indices iff `k ≡ k' (mod N)`.
2. `jitter_phasor_gaussian`: `E[exp(2π i f ε)] = exp(-2π² f² σ²)` for `ε ~ N(0, σ²)`;
   `poisson_jitter_atten`: monotonicity/threshold algebra for that factor.
3. `poisson_kl_clutter_degradation`: Poisson KL rate nonnegativity, rigidity, and strict
   degradation under shared additive background.
-/

namespace Formal.Stats.EventSpectral

/-- **Theorem 1 (Discrete aliasing and folding identities).**
For any uniform sampling rate `f_s > 0`, any frequency `f`, and any integers `k, n : ℤ`:
(a) Frequency shift invariance: `cos(2π (f + k f_s) n / f_s) = cos(2π f n / f_s)`;
(b) Nyquist folding invariance: `cos(2π (k f_s - f) n / f_s) = cos(2π f n / f_s)`;
(c) Whenever `f_s / 2 < f_max` and `f_max < f_s`, the strictly lower frequency `f_alias = f_s - f_max`
    satisfies `0 < f_alias < f_s / 2 < f_max` while generating identically equal cosine samples at
    every frame index `n : ℤ`. -/
theorem nyquist_aliasing_wall {fs f fmax : ℝ} (hfs : 0 < fs) :
    (∀ k n : ℤ, Real.cos (2 * Real.pi * (f + (k : ℝ) * fs) * (n : ℝ) / fs) =
      Real.cos (2 * Real.pi * f * (n : ℝ) / fs)) ∧
    (∀ k n : ℤ, Real.cos (2 * Real.pi * ((k : ℝ) * fs - f) * (n : ℝ) / fs) =
      Real.cos (2 * Real.pi * f * (n : ℝ) / fs)) ∧
    (fs / 2 < fmax → fmax < fs →
      let falias : ℝ := fs - fmax
      0 < falias ∧ falias < fs / 2 ∧
        ∀ n : ℤ, Real.cos (2 * Real.pi * falias * (n : ℝ) / fs) =
          Real.cos (2 * Real.pi * fmax * (n : ℝ) / fs)) := by
  have hfs_ne : fs ≠ 0 := ne_of_gt hfs
  refine ⟨?_, ?_, ?_⟩
  · intro k n
    have harg : 2 * Real.pi * (f + (k : ℝ) * fs) * (n : ℝ) / fs =
        2 * Real.pi * f * (n : ℝ) / fs + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hfs_ne]
    rw [harg, Real.cos_add_int_mul_two_pi]
  · intro k n
    have harg : 2 * Real.pi * ((k : ℝ) * fs - f) * (n : ℝ) / fs =
        -(2 * Real.pi * f * (n : ℝ) / fs) + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hfs_ne]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  · intro hgt hlt falias
    refine ⟨by dsimp [falias]; linarith, by dsimp [falias]; linarith, ?_⟩
    intro n
    have harg : 2 * Real.pi * falias * (n : ℝ) / fs =
        -(2 * Real.pi * fmax * (n : ℝ) / fs) + (n : ℝ) * (2 * Real.pi) := by
      dsimp [falias]; field_simp [hfs_ne]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- **Theorem 1b (Aliasing of discrete frequencies on `N` uniform samples: exact characterisation).**
For `N > 0` and integers `k, k'`, the complex exponentials `n ↦ exp(2π i k n / N)` and
`n ↦ exp(2π i k' n / N)` agree at every sample index `n : ℤ` if and only if `k ≡ k' (mod N)`.
Remark: the sample vectors of `k` and `k + N` therefore coincide (aliasing); the statement
quantifies over all integer sample indices `n`. -/
theorem dft_alias_iff (N : ℕ) (hN : 0 < N) (k k' : ℤ) :
    (∀ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (n : ℂ) / (N : ℂ))) ↔
      k ≡ k' [ZMOD (N : ℤ)] := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 1)
    have h2 : (k : ℂ) = (k' : ℂ) + (m : ℂ) * (N : ℂ) := by
      field_simp at hm
      push_cast at hm
      linear_combination hm
    have h3 : k = k' + m * (N : ℤ) := by exact_mod_cast h2
    exact Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩
  · intro h n
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h.symm
    have h2 : (k : ℂ) = (k' : ℂ) + (N : ℂ) * (m : ℂ) := by
      have : k = k' + (N : ℤ) * m := by linarith
      exact_mod_cast this
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨m * n, ?_⟩
    rw [h2]; push_cast; field_simp

/-- **Theorem 2a (Origin of the jitter attenuation factor).**
If the event timestamp error is `ε ~ N(0, σ²)` then the phasor `E[exp(2π i f ε)]`
(the characteristic function at `2π f`) equals the real number `exp(-2 π² f² σ²)`.
This is the factor `A` used in `poisson_jitter_atten`; it follows from Mathlib's Gaussian
characteristic function. -/
theorem jitter_phasor_gaussian (f : ℝ) (σ : NNReal) :
    MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) (2 * Real.pi * f) =
      ((Real.exp (-2 * Real.pi ^ 2 * f ^ 2 * (σ : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [ProbabilityTheory.charFun_gaussianReal]
  push_cast
  congr 1
  ring

/-- **Theorem 2 (Timestamp-Jitter Spectral Attenuation & Precision Tolerance).**
For frequency `f₀ > 0`, Gaussian timestamp jitter `σ_t > 0`, and attenuation tolerance `δ ∈ (0, 1)`:
`A(f₀, σ_t) = exp(-2 π^2 f₀^2 σ_t^2)` lies strictly in `(0, 1)`, and
`1 - δ ≤ A(f₀, σ_t) ↔ σ_t ≤ √(-Real.log (1 - δ)) / (Real.sqrt 2 * Real.pi * f₀)`. -/
theorem poisson_jitter_atten {f₀ σt δ : ℝ} (hf₀ : 0 < f₀) (hσ : 0 < σt) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let A : ℝ := Real.exp (-2 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2)
    0 < A ∧ A < 1 ∧
      (1 - δ ≤ A ↔ σt ≤ Real.sqrt (-Real.log (1 - δ)) / (Real.sqrt 2 * Real.pi * f₀)) := by
  intro A
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hmlog : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg h1δ (by linarith))
  have hden : 0 < Real.sqrt 2 * Real.pi * f₀ := by positivity
  have hexp_neg : -2 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2 < 0 := by
    have hpos : 0 < 2 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2 := by positivity
    linarith
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hexp_neg, ?_⟩
  have hlog_iff : 1 - δ ≤ A ↔ 2 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2 ≤ -Real.log (1 - δ) := by
    dsimp [A]
    constructor
    · intro h
      have h1 := Real.log_le_log h1δ h
      rw [Real.log_exp] at h1; linarith
    · intro h
      have h1 := Real.exp_le_exp.mpr (by linarith : Real.log (1 - δ) ≤ -2 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2)
      rwa [Real.exp_log h1δ] at h1
  rw [hlog_iff]
  have hsq_eq : (Real.sqrt 2 * Real.pi * f₀ * σt) ^ 2 = 2 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · intro h
    have hsq : (Real.sqrt 2 * Real.pi * f₀ * σt) ^ 2 ≤ -Real.log (1 - δ) := by linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt
    exact (le_div_iff₀ hden).mpr (by linarith)
  · intro h
    have h1 : Real.sqrt 2 * Real.pi * f₀ * σt ≤ Real.sqrt (-Real.log (1 - δ)) := by
      have := (le_div_iff₀ hden).mp h; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (le_of_lt hmlog), hsq_eq] at h2
    exact h2

/-- **Theorem 3 (Poisson KL Divergence Rate & Strict Background-Clutter Degradation).**
For positive Poisson rates `λ₁, λ₀ > 0`, define `D_Pois(a, b) = a * log(a / b) - a + b`.
(a) `0 ≤ D_Pois(λ₁, λ₀)` with equality iff `λ₁ = λ₀`;
(b) Adding any positive shared background clutter `c > 0` strictly degrades discrimination:
    `λ₁ ≠ λ₀ → D_Pois(λ₁ + c, λ₀ + c) < D_Pois(λ₁, λ₀)`. -/
theorem poisson_kl_clutter_degradation {l1 l0 c : ℝ} (h1 : 0 < l1) (h0 : 0 < l0) (hc : 0 < c) :
    let D : ℝ → ℝ → ℝ := fun a b => a * Real.log (a / b) - a + b
    0 ≤ D l1 l0 ∧ (D l1 l0 = 0 ↔ l1 = l0) ∧
      (l1 ≠ l0 → D (l1 + c) (l0 + c) < D l1 l0) := by
  intro D
  have hnn : 0 ≤ D l1 l0 := by
    dsimp [D]
    have hlog := Real.log_le_sub_one_of_pos (div_pos h0 h1)
    have hinv : Real.log (l0 / l1) = -Real.log (l1 / l0) := by rw [← Real.log_inv, inv_div]
    have hm := mul_le_mul_of_nonneg_left (by linarith : -Real.log (l1 / l0) ≤ l0 / l1 - 1) (le_of_lt h1)
    have hc1 : l1 * (l0 / l1 - 1) = l0 - l1 := by field_simp [ne_of_gt h1]
    linarith
  refine ⟨hnn, ⟨?_, ?_⟩, ?_⟩
  · intro hz
    by_contra hne
    have hne1 : l0 / l1 ≠ 1 := fun h => hne ((div_eq_one_iff_eq (ne_of_gt h1)).mp h).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos h0 h1) hne1
    have hinv : Real.log (l0 / l1) = -Real.log (l1 / l0) := by rw [← Real.log_inv, inv_div]
    have hm := mul_lt_mul_of_pos_left (by linarith : -Real.log (l1 / l0) < l0 / l1 - 1) h1
    have hc1 : l1 * (l0 / l1 - 1) = l0 - l1 := by field_simp [ne_of_gt h1]
    dsimp [D] at hz
    linarith
  · rintro rfl
    dsimp [D]
    rw [div_self (ne_of_gt h1), Real.log_one]; ring
  · intro hne
    let g : ℝ → ℝ := fun t => (l1 + t) * Real.log ((l1 + t) / (l0 + t)) - (l1 - l0)
    have hg_eq : ∀ t : ℝ, D (l1 + t) (l0 + t) = g t := fun t => by dsimp [D, g]; ring
    rw [hg_eq c, show D l1 l0 = g 0 by dsimp [D, g]; simp only [add_zero]; ring]
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (Real.log ((l1 + t) / (l0 + t)) + 1 - (l1 + t) / (l0 + t)) t := by
      intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      have h1t : 0 < l1 + t := by linarith
      have h0t : 0 < l0 + t := by linarith
      have hd1 : HasDerivAt (fun x => l1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add l1
      have hd0 : HasDerivAt (fun x => l0 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add l0
      have hlog1 : HasDerivAt (fun x => Real.log (l1 + x)) (1 / (l1 + t)) t := by
        simpa using hd1.log (ne_of_gt h1t)
      have hlog0 : HasDerivAt (fun x => Real.log (l0 + x)) (1 / (l0 + t)) t := by
        simpa using hd0.log (ne_of_gt h0t)
      have hq : HasDerivAt (fun x => Real.log ((l1 + x) / (l0 + x)))
          (1 / (l1 + t) - 1 / (l0 + t)) t := by
        have heq_f : (fun x => Real.log ((l1 + x) / (l0 + x))) =ᶠ[nhds t]
            (fun x => Real.log (l1 + x) - Real.log (l0 + x)) := by
          have hmem : Set.Ioi (-min l1 l0) ∈ nhds t :=
            Ioi_mem_nhds (by have := lt_min h1 h0; linarith)
          filter_upwards [hmem] with x hx
          have hmin : -min l1 l0 < x := hx
          have hx1 : 0 < l1 + x := by linarith [min_le_left l1 l0]
          have hx0 : 0 < l0 + x := by linarith [min_le_right l1 l0]
          exact Real.log_div (ne_of_gt hx1) (ne_of_gt hx0)
        exact (hlog1.sub hlog0).congr_of_eventuallyEq heq_f
      have hprod := hd1.mul hq
      have hsub := hprod.sub_const (l1 - l0)
      convert hsub using 1
      field_simp [ne_of_gt h1t, ne_of_gt h0t]
      ring
    have hstrict : StrictAntiOn g (Set.Ici (0 : ℝ)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 0)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hderiv t ht0).deriv]
        have h1t : 0 < l1 + t := by linarith
        have h0t : 0 < l0 + t := by linarith
        have hne_r : (l1 + t) / (l0 + t) ≠ 1 := by
          intro h
          have := (div_eq_one_iff_eq (ne_of_gt h0t)).mp h
          exact hne (by linarith)
        have hlt := Real.log_lt_sub_one_of_pos (div_pos h1t h0t) hne_r
        linarith
    exact hstrict (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (le_of_lt hc)) hc

end Formal.Stats.EventSpectral
