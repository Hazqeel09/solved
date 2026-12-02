import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Multi-Beam Converging Gaussian Optics, Voxel Fluence Contrast, and Pointing-Jitter Bounds

Five exact geometric and Gaussian-optics theorems for converging multi-beam voxels:
1. `gaussian_beam_envelope`: Exact axial peak irradiance decay `I₀(z) = I₀(0) / (1 + (z / z_R)^2)`,
   half-peak uniquely at `|z| = z_R`, and far-field spot divergence `w(z) > λ |z| / (π w₀)`.
2. `multibeam_voxel_ratio`: `M`-beam converging voxel peak-to-off-focus fluence contrast
   `Φ(x*) / Φ_off(z) ≥ M * (1 + (z / z_R)^2) ≥ M`, and exact feasibility `M ≥ Φ_target / Φ_MPE`.
3. `aperture_separation_rad`: Opposite beams across aperture `D` converging at range `L` separate
   by `D |z| / L`, clearing `2 w₀` iff `|z| ≥ 2 w₀ L / D`.
4. `pointing_jitter_strehl`: Focal fluence attenuation `∑_m Φ₀ exp(-2 Δ_m^2 / w^2)` bounded below
   by `M Φ₀ exp(-2 L^2 σ_α^2 / w^2)`, retaining fraction `≥ η` iff `L σ_α ≤ w √(-(ln η) / 2)`.
5. `eye_safe_fluence_budget`: Exact total-vs-per-beam power conservation under `M`-beam splitting:
   total power is bounded below by `(π w₀^2 / 2) Φ_target` independently of `M`, while per-beam
   power decreases as `P_tot / M`.
-/

namespace Formal.Physics.VoxelOptics

open scoped BigOperators

/-- **Theorem 1 (Gaussian Beam Axial Irradiance Decay & Far-Field Divergence).**
For power `P₀ > 0`, beam waist `w₀ > 0`, wavelength `lam > 0`, Rayleigh range
`zR = π w₀^2 / lam`, spot radius `w(z) = w₀ √(1 + (z / zR)^2)`, and axial peak irradiance
`I₀(z) = 2 P₀ / (π w(z)^2)`:
(a) `I₀(z) = I₀(0) / (1 + (z / zR)^2) ≤ I₀(0)`;
(b) `I₀(z) = I₀(0) / 2 ↔ |z| = zR`;
(c) For all `z ≠ 0`, `lam * |z| / (Real.pi * w₀) < w(z)`. -/
theorem gaussian_beam_envelope {P₀ w₀ lam z : ℝ}
    (hP : 0 < P₀) (hw : 0 < w₀) (hlam : 0 < lam) :
    let zR : ℝ := Real.pi * w₀ ^ 2 / lam
    let w : ℝ → ℝ := fun x => w₀ * Real.sqrt (1 + (x / zR) ^ 2)
    let I0 : ℝ → ℝ := fun x => 2 * P₀ / (Real.pi * (w x) ^ 2)
    I0 z = I0 0 / (1 + (z / zR) ^ 2) ∧
      I0 z ≤ I0 0 ∧
      (I0 z = I0 0 / 2 ↔ |z| = zR) ∧
      (z ≠ 0 → lam * |z| / (Real.pi * w₀) < w z) := by
  intro zR w I0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hzR : 0 < zR := by dsimp [zR]; positivity
  have hfac : 0 < 1 + (z / zR) ^ 2 := by positivity
  have hI0_0 : I0 0 = 2 * P₀ / (Real.pi * w₀ ^ 2) := by
    dsimp [I0, w]; simp
  have hI0_0_pos : 0 < I0 0 := by rw [hI0_0]; positivity
  have hI0_z : I0 z = I0 0 / (1 + (z / zR) ^ 2) := by
    dsimp [I0, w]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hfac)]
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, mul_one]
    field_simp [ne_of_gt hpi, ne_of_gt hw, ne_of_gt hfac]
  refine ⟨hI0_z, ?_, ?_, ?_⟩
  · rw [hI0_z]
    exact div_le_self (le_of_lt hI0_0_pos) (by linarith [sq_nonneg (z / zR)])
  · rw [hI0_z]
    constructor
    · intro heq
      have hden : 1 + (z / zR) ^ 2 = 2 := by
        have h1 := (div_eq_div_iff (ne_of_gt hfac) (by norm_num : (2 : ℝ) ≠ 0)).mp heq
        nlinarith [hI0_0_pos]
      have hsq : (z / zR) ^ 2 = 1 := by linarith
      have habs : |z / zR| = 1 := by
        have := sq_eq_one_iff.mp hsq
        rcases this with h | h <;> simp [h]
      rw [abs_div, abs_of_pos hzR] at habs
      exact (div_eq_one_iff_eq (ne_of_gt hzR)).mp habs
    · intro habs
      have hdiv : (z / zR) ^ 2 = 1 := by
        rw [div_pow, ← sq_abs z, habs, div_self (ne_of_gt (pow_pos hzR 2))]
      rw [hdiv]; ring
  · intro hz
    have hdiv_eq : lam * |z| / (Real.pi * w₀) = w₀ * (|z| / zR) := by
      dsimp [zR]; field_simp [ne_of_gt hpi, ne_of_gt hw, ne_of_gt hlam]
    rw [hdiv_eq]
    dsimp [w]
    apply mul_lt_mul_of_pos_left _ hw
    calc |z| / zR = Real.sqrt ((|z| / zR) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt ((z / zR) ^ 2) := by rw [div_pow, sq_abs, ← div_pow]
      _ < Real.sqrt (1 + (z / zR) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- **Theorem 2 (`M`-Beam Converging Voxel Peak-to-Off-Focus Contrast & Eye-Safe Threshold).**
For `M ≥ 1` beams each of focal peak fluence `Φ₀ > 0` converging at the focus (`Φ_peak = M * Φ₀`):
(a) At axial offset `z` outside beam overlap where at most 1 beam contributes
    `Φ_off = Φ₀ / (1 + (z / z_R)^2)`, exact contrast equals `M * (1 + (z / z_R)^2) ≥ M`;
(b) Achieving `M * Φ₀ ≥ Φ_target` while obeying single-beam safety `Φ₀ ≤ Φ_MPE` (`Φ_MPE > 0`)
    requires `M ≥ Φ_target / Φ_MPE`, and setting `Φ₀ = Φ_MPE` suffices whenever `M ≥ Φ_target / Φ_MPE`. -/
theorem multibeam_voxel_ratio {M Φ₀ Φtarget Φmpe z zR : ℝ}
    (hM : 1 ≤ M) (hΦ₀ : 0 < Φ₀) (hMPE : 0 < Φmpe) :
    let Φpeak : ℝ := M * Φ₀
    let Φoff : ℝ := Φ₀ / (1 + (z / zR) ^ 2)
    Φpeak / Φoff = M * (1 + (z / zR) ^ 2) ∧
      M ≤ Φpeak / Φoff ∧
      ((∃ Φ : ℝ, 0 < Φ ∧ Φ ≤ Φmpe ∧ Φtarget ≤ M * Φ) ↔ Φtarget / Φmpe ≤ M) := by
  intro Φpeak Φoff
  have hfac : 1 ≤ 1 + (z / zR) ^ 2 := by linarith [sq_nonneg (z / zR)]
  have hratio : Φpeak / Φoff = M * (1 + (z / zR) ^ 2) := by
    dsimp [Φpeak, Φoff]
    field_simp [ne_of_gt hΦ₀, ne_of_gt (by linarith : 0 < 1 + (z / zR) ^ 2)]
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio]; nlinarith
  · constructor
    · rintro ⟨Φ, _hΦ, hle, hhit⟩
      have h1 : Φtarget ≤ M * Φmpe := le_trans hhit (mul_le_mul_of_nonneg_left hle (by linarith))
      exact (div_le_iff₀ hMPE).mpr h1
    · intro hge
      refine ⟨Φmpe, hMPE, le_refl _, (div_le_iff₀ hMPE).mp hge⟩

/-- **Theorem 3 (Aperture-Diameter Beam-Separation Clearance Distance).**
Two opposite beams launched from aperture diameter `D > 0` converging at range `L > 0` separate
laterally by `s(z) = D * |z| / L` at axial distance `|z|` from focus; complete `2 w₀` spot
separation `2 w₀ ≤ s(z)` holds iff `2 * w₀ * L / D ≤ |z|`. -/
theorem aperture_separation_rad {D L w₀ z : ℝ} (hD : 0 < D) (hL : 0 < L) :
    2 * w₀ ≤ D * |z| / L ↔ 2 * w₀ * L / D ≤ |z| := by
  constructor
  · intro h
    have h1 : 2 * w₀ * L ≤ D * |z| := (le_div_iff₀ hL).mp h
    exact (div_le_iff₀ hD).mpr (by linarith)
  · intro h
    have h1 : 2 * w₀ * L ≤ |z| * D := (div_le_iff₀ hD).mp h
    exact (le_div_iff₀ hL).mpr (by linarith)

/-- **Theorem 4 (Angular Pointing-Jitter Focal Fluence Attenuation & Tolerance).**
For `M` beams of focal fluence `Φ₀ > 0`, spot radius `w > 0`, and lateral pointing offsets
`|Δ m| ≤ L * σ_α` (`L, σ_α ≥ 0`):
(a) `M * Φ₀ * exp(-2 * L^2 * σ_α^2 / w^2) ≤ ∑ m : Fin M, Φ₀ * exp(-2 * (Δ m)^2 / w^2) ≤ M * Φ₀`;
(b) For target retention fraction `η ∈ (0, 1)`, `η ≤ exp(-2 * L^2 * σ_α^2 / w^2)` holds iff
    `L * σ_α ≤ w * √(-Real.log η / 2)`. -/
theorem pointing_jitter_strehl {M : ℕ} (Δ : Fin M → ℝ) {Φ₀ w L σα η : ℝ}
    (hΦ : 0 < Φ₀) (hw : 0 < w) (hL : 0 ≤ L) (hσ : 0 ≤ σα)
    (hΔ : ∀ m : Fin M, |Δ m| ≤ L * σα) (hη0 : 0 < η) (hη1 : η < 1) :
    ((M : ℝ) * Φ₀ * Real.exp (-2 * L ^ 2 * σα ^ 2 / w ^ 2) ≤
      ∑ m : Fin M, Φ₀ * Real.exp (-2 * (Δ m) ^ 2 / w ^ 2)) ∧
    ((∑ m : Fin M, Φ₀ * Real.exp (-2 * (Δ m) ^ 2 / w ^ 2)) ≤ (M : ℝ) * Φ₀) ∧
    (η ≤ Real.exp (-2 * L ^ 2 * σα ^ 2 / w ^ 2) ↔ L * σα ≤ w * Real.sqrt (-Real.log η / 2)) := by
  have hw2 : 0 < w ^ 2 := pow_pos hw 2
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ m : Fin M,
        Φ₀ * Real.exp (-2 * L ^ 2 * σα ^ 2 / w ^ 2) ≤ Φ₀ * Real.exp (-2 * (Δ m) ^ 2 / w ^ 2) := by
      intro m
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hΦ)
      apply Real.exp_le_exp.mpr
      have hsq : (Δ m) ^ 2 ≤ (L * σα) ^ 2 := by
        rw [← sq_abs (Δ m)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔ m) 2
      have hmul : -2 * L ^ 2 * σα ^ 2 ≤ -2 * (Δ m) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right hmul (le_of_lt hw2)
    calc (M : ℝ) * Φ₀ * Real.exp (-2 * L ^ 2 * σα ^ 2 / w ^ 2)
        = ∑ _m : Fin M, Φ₀ * Real.exp (-2 * L ^ 2 * σα ^ 2 / w ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ m : Fin M, Φ₀ * Real.exp (-2 * (Δ m) ^ 2 / w ^ 2) :=
          Finset.sum_le_sum fun m _ => hterm m
  · calc ∑ m : Fin M, Φ₀ * Real.exp (-2 * (Δ m) ^ 2 / w ^ 2)
        ≤ ∑ _m : Fin M, Φ₀ := by
          apply Finset.sum_le_sum
          intro m _
          have hle1 : Real.exp (-2 * (Δ m) ^ 2 / w ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Δ m)]) (le_of_lt hw2)
          nlinarith
      _ = (M : ℝ) * Φ₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  · have hmlog : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hη0 hη1)
    have hlog_iff : η ≤ Real.exp (-2 * L ^ 2 * σα ^ 2 / w ^ 2) ↔
        2 * L ^ 2 * σα ^ 2 / w ^ 2 ≤ -Real.log η := by
      have hneg_eq : -2 * L ^ 2 * σα ^ 2 / w ^ 2 = -(2 * L ^ 2 * σα ^ 2 / w ^ 2) := by ring
      constructor
      · intro h
        have h1 := Real.log_le_log hη0 h
        rw [Real.log_exp, hneg_eq] at h1; linarith
      · intro h
        have h1 := Real.exp_le_exp.mpr (by rw [hneg_eq]; linarith : Real.log η ≤ -2 * L ^ 2 * σα ^ 2 / w ^ 2)
        rwa [Real.exp_log hη0] at h1
    rw [hlog_iff]
    constructor
    · intro h
      have h1 : (L * σα / w) ^ 2 ≤ -Real.log η / 2 := by
        have h2 : 2 * L ^ 2 * σα ^ 2 ≤ -Real.log η * w ^ 2 := (div_le_iff₀ hw2).mp h
        rw [div_pow, mul_pow, div_le_div_iff₀ hw2 (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hrt := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at hrt
      have := (div_le_iff₀ hw).mp hrt
      linarith
    · intro h
      have h1 : L * σα / w ≤ Real.sqrt (-Real.log η / 2) := (div_le_iff₀ hw).mpr (by linarith)
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow] at hsq
      have h2 := (div_le_div_iff₀ hw2 (by norm_num : (0 : ℝ) < 2)).mp hsq
      rw [div_le_iff₀ hw2]
      linarith

/-- **Theorem 5 (Total vs. Per-Beam Power Conservation under `M`-Beam Voxel Splitting).**
With `M ≥ 1` beams each of power `P₀ = (π w₀^2 / 2) Φ₀`, total optical power `P_tot = M * P₀`
achieves focal fluence `M * Φ₀ ≥ Φ_target` iff `P_tot ≥ (π w₀^2 / 2) * Φ_target` (independent of `M`),
while each individual beam power satisfies `P₀ = P_tot / M`. -/
theorem eye_safe_fluence_budget {M w₀ Φ₀ Φtarget : ℝ} (hM : 0 < M) (hw : 0 < w₀) :
    let P₀ : ℝ := Real.pi * w₀ ^ 2 / 2 * Φ₀
    let Ptot : ℝ := M * P₀
    (Φtarget ≤ M * Φ₀ ↔ Real.pi * w₀ ^ 2 / 2 * Φtarget ≤ Ptot) ∧ P₀ = Ptot / M := by
  intro P₀ Ptot
  have hpi : 0 < Real.pi := Real.pi_pos
  have harea : 0 < Real.pi * w₀ ^ 2 / 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hPtot_eq : Ptot = Real.pi * w₀ ^ 2 / 2 * (M * Φ₀) := by dsimp [Ptot, P₀]; ring
    rw [hPtot_eq]
    exact ⟨fun h => mul_le_mul_of_nonneg_left h (le_of_lt harea),
      fun h => le_of_mul_le_mul_left h harea⟩
  · dsimp [Ptot]; field_simp [ne_of_gt hM]

end Formal.Physics.VoxelOptics
