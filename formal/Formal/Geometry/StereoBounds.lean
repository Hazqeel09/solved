import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Shared-Frame Stereo Triangulation, Common-Mode Cancellation, and Sub-Pixel Log-Contrast Floors

Five exact projective-geometry and photometric-detection theorems:
1. `stereo_triang_envelope`: Exact worst-case depth error envelope for rectified stereo
   `z = f b / d` under bounded disparity error `|δd| ≤ σ_d < d`, and exact anisotropy ratio
   `(z^2 / (f b)) / (z / f) = z / b`.
2. `common_mode_cancel`: Under shared-frame affine/rigid calibration perturbations
   `p̂_k = (1 + ε_s) (δR p_k) + δt + η_k`, the shared translation `δt` cancels identically in
   `p̂₁ - p̂₂` and calibration error scales as `O(‖p₁ - p₂‖)` (vanishing as `p₂ → p₁`).
3. `subpixel_log_contrast`: Exact necessary and sufficient condition for a sub-pixel target of
   area fraction `η ∈ (0, 1]` and radiance ratio `ρ > 0` to exceed log-contrast threshold `Θ > 0`,
   proving a hard dark-target impossibility wall `η < 1 - exp(-Θ)` vs. universal bright-target
   feasibility `ρ ≥ 1 + (exp Θ - 1) / η`.
4. `disparity_depth_box`: Minimum stereo baseline `b ≥ z_max^2 σ_d / (f ε_z)` for worst-case
   first-order depth accuracy `≤ ε_z` across `[z_min, z_max]`.
5. `baseline_sweet_spot`: Exact feasibility condition `b ≤ d_max^2 ε_z / (f σ_d)` for a nonempty
   certified depth box `[f b / d_max, √(f b ε_z / σ_d)]`.
-/

namespace Formal.Geometry.StereoBounds

/-- **Theorem 1 (Rectified Stereo Anisotropic Triangulation Envelope).**
For focal length `f > 0`, baseline `b > 0`, true disparity `d > 0` (depth `z = f * b / d`),
and disparity perturbation `|δd| ≤ σ_d < d`:
(a) Exact worst-case depth error `|f * b / (d + δd) - z| ≤ z^2 * σ_d / (f * b - z * σ_d)`;
(b) First-order depth-to-lateral sensitivity ratio `(z^2 / (f * b)) / (z / f) = z / b`. -/
theorem stereo_triang_envelope {f b d δd σd : ℝ} (hf : 0 < f) (hb : 0 < b) (hd : 0 < d)
    (hδ : |δd| ≤ σd) (hσ : σd < d) :
    let z : ℝ := f * b / d
    |f * b / (d + δd) - z| ≤ z ^ 2 * σd / (f * b - z * σd) ∧
      (z ^ 2 / (f * b)) / (z / f) = z / b := by
  intro z
  have hfb : 0 < f * b := mul_pos hf hb
  have hz_pos : 0 < z := div_pos hfb hd
  have hσ_nn : 0 ≤ σd := le_trans (abs_nonneg δd) hδ
  have hd_sub : 0 < d - σd := sub_pos.mpr hσ
  have hd_add : d - σd ≤ d + δd := by
    have := (abs_le.mp hδ).1
    linarith
  have hd_add_pos : 0 < d + δd := by linarith
  have hdiff : f * b / (d + δd) - z = -(f * b * δd) / (d * (d + δd)) := by
    dsimp [z]
    field_simp [ne_of_gt hd, ne_of_gt hd_add_pos]
    ring
  have habs : |f * b / (d + δd) - z| = f * b * |δd| / (d * (d + δd)) := by
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hfb, abs_of_pos (mul_pos hd hd_add_pos)]
  have hden_pos : 0 < f * b - z * σd := by
    have heq : f * b - z * σd = f * b * (d - σd) / d := by
      dsimp [z]; field_simp [ne_of_gt hd]
    rw [heq]; positivity
  have hrhs_eq : z ^ 2 * σd / (f * b - z * σd) = f * b * σd / (d * (d - σd)) := by
    dsimp [z]
    field_simp [ne_of_gt hd, ne_of_gt hfb, ne_of_gt hd_sub]
  refine ⟨?_, ?_⟩
  · rw [habs, hrhs_eq]
    have hnum : f * b * |δd| ≤ f * b * σd := mul_le_mul_of_nonneg_left hδ (le_of_lt hfb)
    have hden_le : d * (d - σd) ≤ d * (d + δd) := mul_le_mul_of_nonneg_left hd_add (le_of_lt hd)
    calc f * b * |δd| / (d * (d + δd))
        ≤ f * b * σd / (d * (d + δd)) := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hd hd_add_pos))
      _ ≤ f * b * σd / (d * (d - σd)) :=
        div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hfb) hσ_nn) (mul_pos hd hd_sub) hden_le
  · field_simp [ne_of_gt hf, ne_of_gt hb, ne_of_gt hz_pos]

/-- **Theorem 2 (Shared-Frame Common-Mode Cancellation Theorem).**
Let two 3D points `p₁, p₂` in a real inner product space be observed through a shared calibrated
frame with scale error `ε_s`, linear rotational perturbation `L` satisfying
`‖L u - u‖ ≤ c_R * ‖u‖` (`c_R ≥ 0`), arbitrary shared translation error `δt`, and per-point
measurement noises `η₁, η₂`:
`p̂_k = (1 + ε_s) • (L p_k) + δt + η_k`.
Then `δt` cancels identically in the relative vector `p̂₁ - p̂₂`, and
`‖(p̂₁ - p̂₂) - (p₁ - p₂)‖ ≤ (|ε_s| + (1 + |ε_s|) * c_R) * ‖p₁ - p₂‖ + ‖η₁ - η₂‖`. -/
theorem common_mode_cancel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] E) {cR εs : ℝ} (hL : ∀ u : E, ‖L u - u‖ ≤ cR * ‖u‖)
    (p₁ p₂ δt η₁ η₂ : E) :
    let ph1 : E := (1 + εs) • (L p₁) + δt + η₁
    let ph2 : E := (1 + εs) • (L p₂) + δt + η₂
    ph1 - ph2 = (1 + εs) • (L (p₁ - p₂)) + (η₁ - η₂) ∧
      ‖(ph1 - ph2) - (p₁ - p₂)‖ ≤
        (|εs| + (1 + |εs|) * cR) * ‖p₁ - p₂‖ + ‖η₁ - η₂‖ := by
  intro ph1 ph2
  have hcancel : ph1 - ph2 = (1 + εs) • (L (p₁ - p₂)) + (η₁ - η₂) := by
    dsimp [ph1, ph2]
    rw [map_sub, smul_sub]
    abel
  refine ⟨hcancel, ?_⟩
  set Δ : E := p₁ - p₂
  have hdecomp : (ph1 - ph2) - Δ = (1 + εs) • (L Δ - Δ) + εs • Δ + (η₁ - η₂) := by
    rw [hcancel, smul_sub, add_smul, one_smul, add_smul, one_smul]
    abel
  have h1 : ‖(1 + εs) • (L Δ - Δ)‖ ≤ (1 + |εs|) * cR * ‖Δ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1a : |1 + εs| ≤ 1 + |εs| := by
      calc |1 + εs| ≤ |1| + |εs| := abs_add_le 1 εs
        _ = 1 + |εs| := by norm_num
    have hmul1 : |1 + εs| * ‖L Δ - Δ‖ ≤ |1 + εs| * (cR * ‖Δ‖) :=
      mul_le_mul_of_nonneg_left (hL Δ) (abs_nonneg _)
    have hcR_nn : 0 ≤ cR * ‖Δ‖ := le_trans (norm_nonneg _) (hL Δ)
    have hmul2 : |1 + εs| * (cR * ‖Δ‖) ≤ (1 + |εs|) * (cR * ‖Δ‖) :=
      mul_le_mul_of_nonneg_right h1a hcR_nn
    linarith
  have h2 : ‖εs • Δ‖ = |εs| * ‖Δ‖ := by rw [norm_smul, Real.norm_eq_abs]
  calc ‖(ph1 - ph2) - Δ‖
      = ‖(1 + εs) • (L Δ - Δ) + εs • Δ + (η₁ - η₂)‖ := by rw [hdecomp]
    _ ≤ ‖(1 + εs) • (L Δ - Δ) + εs • Δ‖ + ‖η₁ - η₂‖ := norm_add_le _ _
    _ ≤ ‖(1 + εs) • (L Δ - Δ)‖ + ‖εs • Δ‖ + ‖η₁ - η₂‖ := by linarith [norm_add_le ((1 + εs) • (L Δ - Δ)) (εs • Δ)]
    _ ≤ (1 + |εs|) * cR * ‖Δ‖ + |εs| * ‖Δ‖ + ‖η₁ - η₂‖ := by linarith
    _ = (|εs| + (1 + |εs|) * cR) * ‖Δ‖ + ‖η₁ - η₂‖ := by ring

/-- **Theorem 3 (Sub-Pixel Log-Contrast Event Detection Floor & Dark-Target Impossibility Wall).**
For target pixel area fraction `η ∈ (0, 1]`, radiance ratio `ρ = I_t / I_bg > 0`, and positive
log-contrast threshold `Θ > 0`, the mixed pixel ratio is `M = 1 - η + η * ρ > 0`.
(a) Bright-target exact threshold: `Θ ≤ Real.log M ↔ 1 + (Real.exp Θ - 1) / η ≤ ρ`.
(b) Dark-target exact threshold: `Θ ≤ -Real.log M ↔ (1 - Real.exp (-Θ)) / η ≤ 1 - ρ`.
(c) Dark-target impossibility wall: if `η < 1 - Real.exp (-Θ)`, then `-Real.log M < Θ` for EVERY
    nonnegative radiance ratio `ρ > 0` (even perfectly black targets fail to trigger!). -/
theorem subpixel_log_contrast {η ρ Θ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hρ : 0 < ρ) :
    let M : ℝ := 1 - η + η * ρ
    0 < M ∧
      (Θ ≤ Real.log M ↔ 1 + (Real.exp Θ - 1) / η ≤ ρ) ∧
      (Θ ≤ -Real.log M ↔ (1 - Real.exp (-Θ)) / η ≤ 1 - ρ) ∧
      (η < 1 - Real.exp (-Θ) → -Real.log M < Θ) := by
  intro M
  have hM_pos : 0 < M := by
    dsimp [M]
    have : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    have : 0 < η * ρ := mul_pos hη0 hρ
    linarith
  refine ⟨hM_pos, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hexp : Real.exp Θ ≤ M := by
        have := Real.exp_le_exp.mpr h
        rwa [Real.exp_log hM_pos] at this
      dsimp [M] at hexp
      have h1 : Real.exp Θ - 1 ≤ η * (ρ - 1) := by linarith
      have h2 : (Real.exp Θ - 1) / η ≤ ρ - 1 := (div_le_iff₀ hη0).mpr (by linarith)
      linarith
    · intro h
      have h1 : (Real.exp Θ - 1) / η ≤ ρ - 1 := by linarith
      have h2 : Real.exp Θ - 1 ≤ η * (ρ - 1) := by
        have := (div_le_iff₀ hη0).mp h1
        linarith
      have hexp : Real.exp Θ ≤ M := by dsimp [M]; linarith
      have hlog := Real.log_le_log (Real.exp_pos Θ) hexp
      rwa [Real.log_exp] at hlog
  · constructor
    · intro h
      have hle : Real.log M ≤ -Θ := by linarith
      have hexp : M ≤ Real.exp (-Θ) := by
        have := Real.exp_le_exp.mpr hle
        rwa [Real.exp_log hM_pos] at this
      dsimp [M] at hexp
      have h1 : 1 - Real.exp (-Θ) ≤ η * (1 - ρ) := by linarith
      exact (div_le_iff₀ hη0).mpr (by linarith)
    · intro h
      have h1 : 1 - Real.exp (-Θ) ≤ η * (1 - ρ) := by
        have := (div_le_iff₀ hη0).mp h
        linarith
      have hexp : M ≤ Real.exp (-Θ) := by dsimp [M]; linarith
      have hlog := Real.log_le_log hM_pos hexp
      rw [Real.log_exp] at hlog
      linarith
  · intro hsmall
    have hM_gt : Real.exp (-Θ) < M := by
      dsimp [M]
      have : 0 < η * ρ := mul_pos hη0 hρ
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos (-Θ)) hM_gt
    rw [Real.log_exp] at hlog
    linarith

/-- **Theorem 4 (Minimum Stereo Baseline for Depth-Box Accuracy).**
Across depth slice `z ∈ [z_min, z_max]` (`0 < z_min ≤ z_max`), achieving first-order depth error
`z^2 * σ_d / (f * b) ≤ ε_z` everywhere on `[z_min, z_max]` is equivalent to
`b ≥ z_max^2 * σ_d / (f * ε_z)`. -/
theorem disparity_depth_box {f b σd εz zmin zmax : ℝ}
    (hf : 0 < f) (hb : 0 < b) (hσ : 0 < σd) (hε : 0 < εz) (hzmin : 0 < zmin) (hzle : zmin ≤ zmax) :
    (∀ z : ℝ, zmin ≤ z → z ≤ zmax → z ^ 2 * σd / (f * b) ≤ εz) ↔
      zmax ^ 2 * σd / (f * εz) ≤ b := by
  have hfb : 0 < f * b := mul_pos hf hb
  have hfε : 0 < f * εz := mul_pos hf hε
  constructor
  · intro hall
    have htop := hall zmax hzle (le_refl zmax)
    have hmul : zmax ^ 2 * σd ≤ εz * (f * b) := (div_le_iff₀ hfb).mp htop
    exact (div_le_iff₀ hfε).mpr (by linarith)
  · intro hb_ge z hz1 hz2
    have hmul : zmax ^ 2 * σd ≤ b * (f * εz) := (div_le_iff₀ hfε).mp hb_ge
    have hz_sq : z ^ 2 ≤ zmax ^ 2 := pow_le_pow_left₀ (by linarith) hz2 2
    have hnum : z ^ 2 * σd ≤ zmax ^ 2 * σd := mul_le_mul_of_nonneg_right hz_sq (le_of_lt hσ)
    exact (div_le_iff₀ hfb).mpr (by linarith)

/-- **Theorem 5 (Certified Stereo Sweet-Spot Box Existence Criterion).**
Given maximum searchable disparity `d_max > 0`, focal length `f > 0`, disparity noise `σ_d > 0`,
and depth-error budget `ε_z > 0`, the near overlap limit `z_min = f * b / d_max` and far accuracy
limit `z_max = √(f * b * ε_z / σ_d)` form a nonempty depth box `z_min ≤ z_max` if and only if
`b ≤ d_max^2 * ε_z / (f * σ_d)`. -/
theorem baseline_sweet_spot {f b dmax σd εz : ℝ}
    (hf : 0 < f) (hb : 0 < b) (hd : 0 < dmax) (hσ : 0 < σd) (hε : 0 < εz) :
    f * b / dmax ≤ Real.sqrt (f * b * εz / σd) ↔ b ≤ dmax ^ 2 * εz / (f * σd) := by
  have hlhs_nn : 0 ≤ f * b / dmax := by positivity
  have hrhs_nn : 0 ≤ f * b * εz / σd := by positivity
  have hsq_iff : f * b / dmax ≤ Real.sqrt (f * b * εz / σd) ↔
      (f * b / dmax) ^ 2 ≤ f * b * εz / σd := by
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ hlhs_nn h 2
      rwa [Real.sq_sqrt hrhs_nn] at h2
    · intro h
      have h2 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq hlhs_nn] at h2
  rw [hsq_iff]
  have hd2 : 0 < dmax ^ 2 := pow_pos hd 2
  have hfσ : 0 < f * σd := mul_pos hf hσ
  have hfb : 0 < f * b := mul_pos hf hb
  constructor
  · intro h
    rw [div_pow, div_le_div_iff₀ hd2 hσ] at h
    have hmul : (f * b) * (f * b * σd) ≤ (f * b) * (dmax ^ 2 * εz) := by linarith
    have hcancel : f * b * σd ≤ dmax ^ 2 * εz := le_of_mul_le_mul_left hmul hfb
    exact (le_div_iff₀ hfσ).mpr (by linarith)
  · intro h
    have h1 : b * (f * σd) ≤ dmax ^ 2 * εz := (le_div_iff₀ hfσ).mp h
    rw [div_pow, div_le_div_iff₀ hd2 hσ]
    have h2 : (f * b) * (f * b * σd) ≤ (f * b) * (dmax ^ 2 * εz) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hfb)
    linarith

end Formal.Geometry.StereoBounds
