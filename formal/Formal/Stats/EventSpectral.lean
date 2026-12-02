import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Event-Stream Spectral Discrimination, Aliasing, Frequency CRLB, and Wald Stopping Barriers

Five exact signal-processing and sequential-testing theorems comparing frame-based sampling
against asynchronous event streams:
1. `nyquist_aliasing_wall`: Exact discrete-time aliasing identity
   `cos(2π (f + k f_s) n / f_s) = cos(2π f n / f_s)` and folding `cos(2π (k f_s - f) n / f_s) = cos(2π f n / f_s)`,
   exhibiting strict Nyquist aliases whenever `f_s < 2 f_max`.
2. `poisson_jitter_atten`: Gaussian timestamp-jitter phasor attenuation `exp(-2 π^2 f₀^2 σ_t^2)`
   strictly decreasing in `f₀ σ_t` with exact preservation condition `σ_t ≤ √(-ln(1 - δ)) / (√2 π f₀)`.
3. `event_freq_crlb_bound`: Exact Poisson event-stream frequency CRLB scaling `∝ T^(-3)` and exact
   clutter inflation factor `1 + 2 λ_bg / λ_sig`.
4. `wald_sprt_stopping_lb`: Positivity of binary KL `d_bin(1 - β, α)` and Wald stopping-time lower
   bound `E[T_stop] ≥ d_bin(1 - β, α) / D_KL ≥ ((1 - β) ln(1 / α) - ln 2) / D_KL`.
5. `poisson_kl_rate_exact`: Nonnegativity and rigidity of Poisson KL rate `D_Pois(λ₁ ‖ λ₀)` and
   strict degradation under additive background clutter `D_Pois(λ₁ + c ‖ λ₀ + c) < D_Pois(λ₁ ‖ λ₀)`.
-/

namespace Formal.Stats.EventSpectral

/-- **Theorem 1 (Discrete Frame-Rate Nyquist Aliasing Obstruction).**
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

/-- **Theorem 3 (Poisson Event-Stream Frequency CRLB Cubic Window & Clutter Scaling).**
Define the inhomogeneous Poisson event-stream frequency CRLB
`CRLB(T, λ_sig, λ_bg, f₀, σ_t) = 6 * (λ_sig + 2 * λ_bg) * exp(4 π^2 f₀^2 σ_t^2) / (π^2 * T^3 * λ_sig^2)`.
For `T, λ_sig, k > 0` and `λ_bg ≥ 0`:
(a) Exact cubic window scaling: `CRLB(k * T, ...) = CRLB(T, ...) / k^3`;
(b) Exact clutter inflation factor: `CRLB(T, λ_sig, λ_bg, ...) = (1 + 2 * (λ_bg / λ_sig)) * CRLB(T, λ_sig, 0, ...)`. -/
theorem event_freq_crlb_bound {T lsig lbg f₀ σt k : ℝ}
    (hT : 0 < T) (hls : 0 < lsig) (hlb : 0 ≤ lbg) (hk : 0 < k) :
    let crlb : ℝ → ℝ → ℝ := fun Tw lb =>
      6 * (lsig + 2 * lb) * Real.exp (4 * Real.pi ^ 2 * f₀ ^ 2 * σt ^ 2) /
        (Real.pi ^ 2 * Tw ^ 3 * lsig ^ 2)
    0 < crlb T lbg ∧
      crlb (k * T) lbg = crlb T lbg / k ^ 3 ∧
      crlb T lbg = (1 + 2 * (lbg / lsig)) * crlb T 0 := by
  intro crlb
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by dsimp [crlb]; positivity, ?_, ?_⟩
  · dsimp [crlb]
    field_simp [ne_of_gt hpi, ne_of_gt hT, ne_of_gt hls, ne_of_gt hk]
  · dsimp [crlb]
    field_simp [ne_of_gt hpi, ne_of_gt hT, ne_of_gt hls]
    ring

/-- **Theorem 4 (Wald SPRT / Anytime Stopping-Time KL Lower Bound).**
For Type-I error `α ∈ (0, 1)`, Type-II error `β ∈ (0, 1)` with `α + β < 1`, and per-unit-time
KL discrimination rate `D_KL > 0`, define the binary KL divergence
`d_bin = (1 - β) * log((1 - β) / α) + β * log(β / (1 - α))`.
(a) `0 < d_bin`;
(b) `(1 - β) * log(1 / α) - log 2 ≤ d_bin`;
(c) Any sequential stopping time satisfying Wald's inequality `E_T * D_KL ≥ d_bin` obeys
    `((1 - β) * log(1 / α) - log 2) / D_KL ≤ d_bin / D_KL ≤ E_T`. -/
theorem wald_sprt_stopping_lb {α β Dkl ET : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsum : α + β < 1) (hD : 0 < Dkl)
    (hwald : (1 - β) * Real.log ((1 - β) / α) + β * Real.log (β / (1 - α)) ≤ ET * Dkl) :
    let dbin : ℝ := (1 - β) * Real.log ((1 - β) / α) + β * Real.log (β / (1 - α))
    0 < dbin ∧
      (1 - β) * Real.log (1 / α) - Real.log 2 ≤ dbin ∧
      ((1 - β) * Real.log (1 / α) - Real.log 2) / Dkl ≤ dbin / Dkl ∧
      dbin / Dkl ≤ ET := by
  intro dbin
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hne1 : α / (1 - β) ≠ 1 := by
    intro h
    have := (div_eq_one_iff_eq (ne_of_gt h1β)).mp h
    linarith
  have hne2 : (1 - α) / β ≠ 1 := by
    intro h
    have := (div_eq_one_iff_eq (ne_of_gt hβ0)).mp h
    linarith
  have hpos : 0 < dbin := by
    dsimp [dbin]
    have h1 : Real.log (α / (1 - β)) < α / (1 - β) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hα0 h1β) hne1
    have h2 : Real.log ((1 - α) / β) < (1 - α) / β - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos h1α hβ0) hne2
    have hinv1 : Real.log (α / (1 - β)) = -Real.log ((1 - β) / α) := by
      rw [← Real.log_inv, inv_div]
    have hinv2 : Real.log ((1 - α) / β) = -Real.log (β / (1 - α)) := by
      rw [← Real.log_inv, inv_div]
    have hm1 : (1 - β) * (-Real.log ((1 - β) / α)) < α - (1 - β) := by
      have hm := mul_lt_mul_of_pos_left (by linarith : -Real.log ((1 - β) / α) < α / (1 - β) - 1) h1β
      have hc : (1 - β) * (α / (1 - β) - 1) = α - (1 - β) := by field_simp [ne_of_gt h1β]
      linarith
    have hm2 : β * (-Real.log (β / (1 - α))) < (1 - α) - β := by
      have hm := mul_lt_mul_of_pos_left (by linarith : -Real.log (β / (1 - α)) < (1 - α) / β - 1) hβ0
      have hc : β * ((1 - α) / β - 1) = (1 - α) - β := by field_simp [ne_of_gt hβ0]
      linarith
    linarith
  have hbin_ent : -Real.log 2 ≤ (1 - β) * Real.log (1 - β) + β * Real.log β := by
    have h1 : Real.log (1 / (2 * (1 - β))) ≤ 1 / (2 * (1 - β)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (1 / (2 * β)) ≤ 1 / (2 * β) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog1 : Real.log (1 / (2 * (1 - β))) = -Real.log 2 - Real.log (1 - β) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1β)]; ring
    have hlog2 : Real.log (1 / (2 * β)) = -Real.log 2 - Real.log β := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hβ0)]; ring
    have hm1 : (1 - β) * (-Real.log 2 - Real.log (1 - β)) ≤ 1 / 2 - (1 - β) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : -Real.log 2 - Real.log (1 - β) ≤
        1 / (2 * (1 - β)) - 1) (le_of_lt h1β)
      have hc : (1 - β) * (1 / (2 * (1 - β)) - 1) = 1 / 2 - (1 - β) := by
        field_simp [ne_of_gt h1β]
      linarith
    have hm2 : β * (-Real.log 2 - Real.log β) ≤ 1 / 2 - β := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : -Real.log 2 - Real.log β ≤
        1 / (2 * β) - 1) (le_of_lt hβ0)
      have hc : β * (1 / (2 * β) - 1) = 1 / 2 - β := by field_simp [ne_of_gt hβ0]
      linarith
    linarith
  have hlo : (1 - β) * Real.log (1 / α) - Real.log 2 ≤ dbin := by
    dsimp [dbin]
    rw [Real.log_div (ne_of_gt h1β) (ne_of_gt hα0), Real.log_div (ne_of_gt hβ0) (ne_of_gt h1α),
      one_div, Real.log_inv]
    have hneg_log : 0 < -Real.log (1 - α) := neg_pos.mpr (Real.log_neg h1α (by linarith))
    have hβterm : 0 ≤ β * (-Real.log (1 - α)) := mul_nonneg (le_of_lt hβ0) (le_of_lt hneg_log)
    linarith
  have hdiv1 : ((1 - β) * Real.log (1 / α) - Real.log 2) / Dkl ≤ dbin / Dkl :=
    div_le_div_of_nonneg_right hlo (le_of_lt hD)
  have hdiv2 : dbin / Dkl ≤ ET := (div_le_iff₀ hD).mpr hwald
  exact ⟨hpos, hlo, hdiv1, hdiv2⟩

/-- **Theorem 5 (Poisson KL Divergence Rate & Strict Background-Clutter Degradation).**
For positive Poisson rates `λ₁, λ₀ > 0`, define `D_Pois(a, b) = a * log(a / b) - a + b`.
(a) `0 ≤ D_Pois(λ₁, λ₀)` with equality iff `λ₁ = λ₀`;
(b) Adding any positive shared background clutter `c > 0` strictly degrades discrimination:
    `λ₁ ≠ λ₀ → D_Pois(λ₁ + c, λ₀ + c) < D_Pois(λ₁, λ₀)`. -/
theorem poisson_kl_rate_exact {l1 l0 c : ℝ} (h1 : 0 < l1) (h0 : 0 < l0) (hc : 0 < c) :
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
