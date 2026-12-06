import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Superposed Gaussian beams through a common focus

Module `Formal.Physics.VoxelOptics`, Lean 4.34.1 / Mathlib.

Model (paraxial, incoherent): a TEM00 beam of power `P` has fluence
`(2P/(π w(z)²)) exp(-2ρ²/w(z)²)` with `w(z)² = w₀²(1 + (z/z_R)²)`; the fluences of beams whose
axes pass through the origin add. Application context (laser or optical dose delivery) is motivation
only; no safety or performance claim is made.

Genuine results:
* `beam_power_conservation`: the Gaussian profile integrates to `P` over any transverse plane
  (exact Gaussian integral over `ℝ²`);
* `beam_fluence_le_peak`: unique maximum at `(z, ρ) = (0, 0)`; `beam_fluence_decay`: exact
  Lorentzian decay on the axis and the bound `peak / (1 + z²/z_R² + 2ρ²/w₀²)` off it;
* `total_fluence_le_focus`, `total_fluence_contrast`: for `M` unit-direction beams in any real
  inner product space the focus is the unique global maximum of the sum, with the quantitative
  contrast `F(r) ≤ F(0) / (1 + c‖r‖²)` and its attainment (`total_fluence_contrast_attained`);
* `jitter_mean_1d`, `jitter_mean_2d`: exact mean on-axis retention `1/(1 + 4s²/w²)` under
  isotropic Gaussian pointing jitter.
Elementary remnants (algebra of the closed forms): `gaussian_beam_envelope`,
`multibeam_voxel_ratio`, `aperture_separation_rad`, `pointing_jitter_strehl`,
`total_power_budget_invariant`.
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

/-- **Theorem 2 (`M`-Beam Converging Voxel Peak-to-Off-Focus Contrast & Budget Threshold (elementary algebra)).**
For `M ≥ 1` beams each of focal peak fluence `Φ₀ > 0` converging at the focus (`Φ_peak = M * Φ₀`):
(a) At axial offset `z` outside beam overlap where at most 1 beam contributes
    `Φ_off = Φ₀ / (1 + (z / z_R)^2)`, exact contrast equals `M * (1 + (z / z_R)^2) ≥ M`;
(b) Achieving `M * Φ₀ ≥ Φ_target` while capping each beam at a per-beam limit `Φ₀ ≤ Φ_cap` (`Φ_cap > 0`)
    requires `M ≥ Φ_target / Φ_cap`, and setting `Φ₀ = Φ_cap` suffices whenever `M ≥ Φ_target / Φ_cap`. -/
theorem multibeam_voxel_ratio {M Φ₀ Φtarget Φcap z zR : ℝ}
    (hM : 1 ≤ M) (hΦ₀ : 0 < Φ₀) (hcap : 0 < Φcap) :
    let Φpeak : ℝ := M * Φ₀
    let Φoff : ℝ := Φ₀ / (1 + (z / zR) ^ 2)
    Φpeak / Φoff = M * (1 + (z / zR) ^ 2) ∧
      M ≤ Φpeak / Φoff ∧
      ((∃ Φ : ℝ, 0 < Φ ∧ Φ ≤ Φcap ∧ Φtarget ≤ M * Φ) ↔ Φtarget / Φcap ≤ M) := by
  intro Φpeak Φoff
  have hfac : 1 ≤ 1 + (z / zR) ^ 2 := by linarith [sq_nonneg (z / zR)]
  have hratio : Φpeak / Φoff = M * (1 + (z / zR) ^ 2) := by
    dsimp [Φpeak, Φoff]
    field_simp [ne_of_gt hΦ₀, ne_of_gt (by linarith : 0 < 1 + (z / zR) ^ 2)]
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio]; nlinarith
  · constructor
    · rintro ⟨Φ, _hΦ, hle, hhit⟩
      have h1 : Φtarget ≤ M * Φcap := le_trans hhit (mul_le_mul_of_nonneg_left hle (by linarith))
      exact (div_le_iff₀ hcap).mpr h1
    · intro hge
      refine ⟨Φcap, hcap, le_refl _, (div_le_iff₀ hcap).mp hge⟩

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
theorem total_power_budget_invariant {M w₀ Φ₀ Φtarget : ℝ} (hM : 0 < M) (hw : 0 < w₀) :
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

/-! ### Gaussian beam profile: power conservation, unique focal maximum, superposition -/

section Profile

/-- Squared spot radius `w(z)² = w₀² (1 + (z/z_R)²)` of a Gaussian beam. -/
noncomputable def beamW2 (w₀ zR z : ℝ) : ℝ := w₀ ^ 2 * (1 + (z / zR) ^ 2)

/-- Fluence of a TEM00 beam of power `P` at axial coordinate `z` and squared transverse distance
`ρ2` from the axis: `(2P / (π w(z)²)) exp(-2 ρ2 / w(z)²)` (standard Gaussian-beam formula; paraxial
model, taken as the definition of the beam). -/
noncomputable def beamFluence (P w₀ zR z ρ2 : ℝ) : ℝ :=
  2 * P / (Real.pi * beamW2 w₀ zR z) * Real.exp (-2 * ρ2 / beamW2 w₀ zR z)

/-- **Power conservation of the Gaussian profile** (exact Gaussian integral): in any transverse
plane the fluence profile `(2P/(π w²)) exp(-2(x²+y²)/w²)` integrates over `ℝ²` to `P`. This is why
the peak value is `2P/(π w²)`. -/
theorem beam_power_conservation (P w : ℝ) (hw : 0 < w) :
    ∫ z : ℝ × ℝ, 2 * P / (Real.pi * w ^ 2) * Real.exp (-2 * (z.1 ^ 2 + z.2 ^ 2) / w ^ 2) = P := by
  have hb : 0 < 2 / w ^ 2 := by positivity
  have hfun : ∀ z : ℝ × ℝ, 2 * P / (Real.pi * w ^ 2) * Real.exp (-2 * (z.1 ^ 2 + z.2 ^ 2) / w ^ 2) =
      2 * P / (Real.pi * w ^ 2) *
        (Real.exp (-(2 / w ^ 2) * z.1 ^ 2) * Real.exp (-(2 / w ^ 2) * z.2 ^ 2)) := by
    intro z
    rw [← Real.exp_add]; congr 2; field_simp; ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (fun x : ℝ => Real.exp (-(2 / w ^ 2) * x ^ 2)) (fun x : ℝ => Real.exp (-(2 / w ^ 2) * x ^ 2)),
    integral_gaussian]
  have hpos : 0 ≤ Real.pi / (2 / w ^ 2) := by positivity
  rw [Real.mul_self_sqrt hpos]
  field_simp

/-- **Unique focal maximum of one beam.** For `P, w₀, zR > 0` and `ρ2 ≥ 0`, the fluence is at most
the focal peak `2P/(π w₀²)`, with equality iff `z = 0` and `ρ2 = 0`. -/
theorem beam_fluence_le_peak {P w₀ zR : ℝ} (hP : 0 < P) (hw : 0 < w₀) (hz : 0 < zR)
    (z ρ2 : ℝ) (hρ : 0 ≤ ρ2) :
    beamFluence P w₀ zR z ρ2 ≤ beamFluence P w₀ zR 0 0 ∧
    (beamFluence P w₀ zR z ρ2 = beamFluence P w₀ zR 0 0 ↔ z = 0 ∧ ρ2 = 0) := by
  have hpi := Real.pi_pos
  have hW0 : beamW2 w₀ zR 0 = w₀ ^ 2 := by simp [beamW2]
  have hWge : w₀ ^ 2 ≤ beamW2 w₀ zR z := by
    unfold beamW2
    nlinarith [sq_nonneg (z / zR), sq_nonneg w₀]
  have hWp : 0 < beamW2 w₀ zR z := lt_of_lt_of_le (by positivity) hWge
  have hpeak : beamFluence P w₀ zR 0 0 = 2 * P / (Real.pi * w₀ ^ 2) := by
    simp [beamFluence, hW0]
  have hA : 2 * P / (Real.pi * beamW2 w₀ zR z) ≤ 2 * P / (Real.pi * w₀ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hWge hpi.le)
  have hApos : 0 < 2 * P / (Real.pi * beamW2 w₀ zR z) := by positivity
  have hE : Real.exp (-2 * ρ2 / beamW2 w₀ zR z) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hWp.le
  have hEpos : 0 < Real.exp (-2 * ρ2 / beamW2 w₀ zR z) := Real.exp_pos _
  have hle : beamFluence P w₀ zR z ρ2 ≤ beamFluence P w₀ zR 0 0 := by
    rw [hpeak]; unfold beamFluence
    calc _ ≤ 2 * P / (Real.pi * beamW2 w₀ zR z) * 1 := mul_le_mul_of_nonneg_left hE hApos.le
      _ ≤ _ := by rw [mul_one]; exact hA
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [hpeak] at heq
    unfold beamFluence at heq
    have hz0 : z = 0 := by
      by_contra hzn
      have hzs : 0 < (z / zR) ^ 2 := by positivity
      have hWgt : w₀ ^ 2 < beamW2 w₀ zR z := by
        unfold beamW2; nlinarith [sq_nonneg w₀, pow_pos hw 2]
      have hAlt : 2 * P / (Real.pi * beamW2 w₀ zR z) < 2 * P / (Real.pi * w₀ ^ 2) :=
        div_lt_div_of_pos_left (by positivity) (by positivity)
          (mul_lt_mul_of_pos_left hWgt hpi)
      have : 2 * P / (Real.pi * beamW2 w₀ zR z) * Real.exp (-2 * ρ2 / beamW2 w₀ zR z) <
          2 * P / (Real.pi * w₀ ^ 2) := by
        calc _ ≤ 2 * P / (Real.pi * beamW2 w₀ zR z) * 1 :=
              mul_le_mul_of_nonneg_left hE hApos.le
          _ < _ := by rw [mul_one]; exact hAlt
      linarith
    subst hz0
    refine ⟨rfl, ?_⟩
    by_contra hρn
    have hρp : 0 < ρ2 := lt_of_le_of_ne hρ (Ne.symm hρn)
    have hexp : Real.exp (-2 * ρ2 / beamW2 w₀ zR 0) < 1 := by
      have hneg : -2 * ρ2 / beamW2 w₀ zR 0 < 0 := div_neg_of_neg_of_pos (by linarith) (by
        rw [hW0]; positivity)
      simpa using Real.exp_lt_exp.mpr hneg
    have hApos0 : 0 < 2 * P / (Real.pi * beamW2 w₀ zR 0) := by positivity
    have := mul_lt_mul_of_pos_left hexp hApos0
    rw [hW0] at this heq
    linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- On the beam axis the decay is exactly Lorentzian: `fluence(z, 0) = peak / (1 + (z/zR)²)`; and
off axis `fluence ≤ peak / (1 + (z/zR)² + 2 ρ2 / w₀²)` (from `exp(-x) ≤ 1/(1+x)`). -/
theorem beam_fluence_decay {P w₀ zR : ℝ} (hP : 0 < P) (hw : 0 < w₀) (hz : 0 < zR)
    (z ρ2 : ℝ) (hρ : 0 ≤ ρ2) :
    beamFluence P w₀ zR z 0 = beamFluence P w₀ zR 0 0 / (1 + (z / zR) ^ 2) ∧
    beamFluence P w₀ zR z ρ2 ≤
      beamFluence P w₀ zR 0 0 / (1 + (z / zR) ^ 2 + 2 * ρ2 / w₀ ^ 2) := by
  have hpi := Real.pi_pos
  have hu : 0 ≤ (z / zR) ^ 2 := sq_nonneg _
  have hW : beamW2 w₀ zR z = w₀ ^ 2 * (1 + (z / zR) ^ 2) := rfl
  have hWp : 0 < beamW2 w₀ zR z := by rw [hW]; positivity
  have hpeak : beamFluence P w₀ zR 0 0 = 2 * P / (Real.pi * w₀ ^ 2) := by
    simp [beamFluence, beamW2]
  refine ⟨?_, ?_⟩
  · rw [hpeak]; unfold beamFluence; rw [hW]; simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
    field_simp
  · rw [hpeak]; unfold beamFluence
    set x := 2 * ρ2 / beamW2 w₀ zR z with hx
    have hx0 : 0 ≤ x := by positivity
    have hexp : Real.exp (-2 * ρ2 / beamW2 w₀ zR z) * (1 + x) ≤ 1 := by
      have h1 := Real.add_one_le_exp x
      have h2 : Real.exp (-2 * ρ2 / beamW2 w₀ zR z) * Real.exp x = 1 := by
        rw [← Real.exp_add]
        have : -2 * ρ2 / beamW2 w₀ zR z + x = 0 := by rw [hx]; ring
        rw [this, Real.exp_zero]
      calc _ ≤ Real.exp (-2 * ρ2 / beamW2 w₀ zR z) * Real.exp x :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := h2
    have hden : 1 + (z / zR) ^ 2 + 2 * ρ2 / w₀ ^ 2 = (1 + (z / zR) ^ 2) * (1 + x) := by
      rw [hx, hW]; field_simp
    have hpos : 0 < 1 + (z / zR) ^ 2 := by linarith
    have hx' : x = 2 * ρ2 / (w₀ ^ 2 * (1 + (z / zR) ^ 2)) := by rw [hx, hW]
    rw [hW] at hexp ⊢
    have e1 : 2 * P / (Real.pi * (w₀ ^ 2 * (1 + (z / zR) ^ 2))) =
        2 * P / (Real.pi * w₀ ^ 2) / (1 + (z / zR) ^ 2) := by field_simp
    have key : ∀ q u e x : ℝ, 0 < q → 0 ≤ u → 0 ≤ x → e * (1 + x) ≤ 1 →
        q / (1 + u) * e ≤ q / ((1 + u) * (1 + x)) := by
      intro q u e x hq hu hx h
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg hq.le (by linarith : (0 : ℝ) ≤ 1 + u))
      nlinarith [h1]
    rw [e1, hden]
    exact key _ _ _ _ (by positivity) hu hx0 hexp

end Profile

/-! ### Superposition of converging beams -/

section Superposition

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]

/-- Total (incoherent) fluence at `r` of beams of power `P`, waist `w₀`, Rayleigh range `zR`,
all passing through the origin with unit directions `u k`: the sum over beams of the single-beam
fluence at axial coordinate `⟪r, u k⟫` and squared distance `‖r‖² - ⟪r, u k⟫²` from that beam's
axis (intensities add; no interference is modelled). -/
noncomputable def totalFluence (P w₀ zR : ℝ) (u : κ → E) (r : E) : ℝ :=
  ∑ k, beamFluence P w₀ zR ((inner ℝ r (u k))) (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2)

lemma perp_nonneg (u : κ → E) (hu : ∀ k, ‖u k‖ = 1) (r : E) (k : κ) :
    0 ≤ ‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2 := by
  have h := abs_real_inner_le_norm r (u k)
  rw [hu k, mul_one] at h
  have := sq_le_sq' (by linarith [abs_nonneg (inner ℝ r (u k)), neg_abs_le (inner ℝ r (u k))]) h
  nlinarith [sq_abs (inner ℝ r (u k)), sq_nonneg ‖r‖, abs_nonneg (inner ℝ r (u k))]

/-- At the common focus all `M = |κ|` beams contribute their peak: `F(0) = M · 2P/(π w₀²)`. -/
theorem total_fluence_focus (P w₀ zR : ℝ) (u : κ → E) :
    totalFluence P w₀ zR u (0 : E) = (Fintype.card κ : ℝ) * beamFluence P w₀ zR 0 0 := by
  simp [totalFluence]

/-- **The focus is the unique global maximum of the superposed fluence.** For `M ≥ 1` unit-direction
beams through the origin, `F(r) ≤ F(0) = M · peak`, with equality iff `r = 0`. -/
theorem total_fluence_le_focus [Nonempty κ] {P w₀ zR : ℝ} (hP : 0 < P) (hw : 0 < w₀)
    (hz : 0 < zR) (u : κ → E) (hu : ∀ k, ‖u k‖ = 1) (r : E) :
    totalFluence P w₀ zR u r ≤ totalFluence P w₀ zR u 0 ∧
    (totalFluence P w₀ zR u r = totalFluence P w₀ zR u 0 ↔ r = 0) := by
  rw [total_fluence_focus]
  have hterm : ∀ k, beamFluence P w₀ zR ((inner ℝ r (u k))) (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2) ≤
      beamFluence P w₀ zR 0 0 := fun k =>
    (beam_fluence_le_peak hP hw hz _ _ (perp_nonneg u hu r k)).1
  have hsum : totalFluence P w₀ zR u r ≤ (Fintype.card κ : ℝ) * beamFluence P w₀ zR 0 0 := by
    calc totalFluence P w₀ zR u r ≤ ∑ _k : κ, beamFluence P w₀ zR 0 0 :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = _ := by simp
  refine ⟨hsum, ⟨fun heq => ?_, fun hr => by rw [hr, total_fluence_focus]⟩⟩
  by_contra hr
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hlt : ∀ k, beamFluence P w₀ zR ((inner ℝ r (u k))) (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2) <
      beamFluence P w₀ zR 0 0 := by
    intro k
    refine lt_of_le_of_ne (hterm k) (fun h => ?_)
    obtain ⟨hz0, hρ0⟩ := ((beam_fluence_le_peak hP hw hz _ _ (perp_nonneg u hu r k)).2).mp h
    rw [hz0] at hρ0
    nlinarith [pow_pos hrpos 2]
  have : totalFluence P w₀ zR u r < ∑ _k : κ, beamFluence P w₀ zR 0 0 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hlt k)
  simp at this
  linarith

/-- **Quantitative focal contrast.** With `c = min (1/zR²) (2/w₀²)`,
`F(r) ≤ F(0) / (1 + c ‖r‖²)`: every point at distance `d` from the focus receives at most the
fraction `1/(1 + c d²)` of the focal fluence. -/
theorem total_fluence_contrast {P w₀ zR : ℝ} (hP : 0 < P) (hw : 0 < w₀) (hz : 0 < zR)
    (u : κ → E) (hu : ∀ k, ‖u k‖ = 1) (r : E) :
    totalFluence P w₀ zR u r ≤
      totalFluence P w₀ zR u 0 / (1 + min (1 / zR ^ 2) (2 / w₀ ^ 2) * ‖r‖ ^ 2) := by
  rw [total_fluence_focus]
  set c := min (1 / zR ^ 2) (2 / w₀ ^ 2) with hc
  have hc0 : 0 ≤ c := le_min (by positivity) (by positivity)
  have hterm : ∀ k, beamFluence P w₀ zR ((inner ℝ r (u k))) (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2) ≤
      beamFluence P w₀ zR 0 0 / (1 + c * ‖r‖ ^ 2) := by
    intro k
    have hρ := perp_nonneg u hu r k
    have h := (beam_fluence_decay hP hw hz ((inner ℝ r (u k))) _ hρ).2
    refine h.trans ?_
    have hpk : 0 < beamFluence P w₀ zR 0 0 := by
      unfold beamFluence beamW2; simp; positivity
    apply div_le_div_of_nonneg_left hpk.le (by positivity)
    have h1 : c ≤ 1 / zR ^ 2 := min_le_left _ _
    have h2 : c ≤ 2 / w₀ ^ 2 := min_le_right _ _
    have e1 : c * (inner ℝ r (u k)) ^ 2 ≤ ((inner ℝ r (u k)) / zR) ^ 2 := by
      rw [div_pow, ← one_div_mul_eq_div]
      calc _ ≤ 1 / zR ^ 2 * (inner ℝ r (u k)) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = _ := by ring
    have e2 : c * (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2) ≤ 2 * (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2) / w₀ ^ 2 := by
      calc _ ≤ 2 / w₀ ^ 2 * (‖r‖ ^ 2 - (inner ℝ r (u k)) ^ 2) := mul_le_mul_of_nonneg_right h2 hρ
        _ = _ := by ring
    nlinarith [e1, e2]
  calc totalFluence P w₀ zR u r ≤ ∑ _k : κ, beamFluence P w₀ zR 0 0 / (1 + c * ‖r‖ ^ 2) :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = _ := by simp [mul_div_assoc]

/-- **Attainment of the contrast bound.** For `M` beams with the same direction (all `u k = e`, `‖e‖ = 1`) and `r = t e`
on the axis, when `1/zR² ≤ 2/w₀²` (so `c = 1/zR²`) the bound of `total_fluence_contrast` is an
equality: `F(t e) = F(0)/(1 + c t²)`. -/
theorem total_fluence_contrast_attained {P w₀ zR : ℝ} (hP : 0 < P) (hw : 0 < w₀) (hz : 0 < zR)
    (hc : 1 / zR ^ 2 ≤ 2 / w₀ ^ 2) (e : E) (he : ‖e‖ = 1) (t : ℝ) :
    totalFluence P w₀ zR (fun _ : κ => e) (t • e) =
      totalFluence P w₀ zR (fun _ : κ => e) 0 /
        (1 + min (1 / zR ^ 2) (2 / w₀ ^ 2) * ‖t • e‖ ^ 2) := by
  have hn : ‖t • e‖ ^ 2 = t ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hi : (inner ℝ (t • e) e) = t := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  rw [min_eq_left hc, hn, total_fluence_focus]
  unfold totalFluence
  simp only [hi, hn, sub_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [(beam_fluence_decay hP hw hz t 0 le_rfl).1]
  have : 1 + 1 / zR ^ 2 * t ^ 2 = 1 + (t / zR) ^ 2 := by rw [div_pow]; ring
  rw [this]; ring

end Superposition

/-! ### Exact mean fluence under Gaussian pointing jitter -/

section Jitter

/-- Density of `N(0, s²)` (explicit form). -/
noncomputable def gaussDensity (s x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * s ^ 2))

/-- **Mean axial retention under 1-D Gaussian jitter** (exact Gaussian convolution):
`E[exp(-2 X²/w²)] = (1 + 4 s²/w²)^(-1/2)` for `X ~ N(0, s²)`, `s, w > 0`. -/
theorem jitter_mean_1d (s w : ℝ) (hs : 0 < s) (hw : 0 < w) :
    ∫ x : ℝ, Real.exp (-2 * x ^ 2 / w ^ 2) * gaussDensity s x =
      Real.sqrt (1 / (1 + 4 * s ^ 2 / w ^ 2)) := by
  have hb : 0 < 2 / w ^ 2 + 1 / (2 * s ^ 2) := by positivity
  have hfun : ∀ x : ℝ, Real.exp (-2 * x ^ 2 / w ^ 2) * gaussDensity s x =
      (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ *
        Real.exp (-(2 / w ^ 2 + 1 / (2 * s ^ 2)) * x ^ 2) := by
    intro x
    unfold gaussDensity
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp; ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have hsq : 0 < Real.sqrt (2 * Real.pi * s ^ 2) := by positivity
  rw [inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

/-- **Mean fluence retained under isotropic 2-D Gaussian jitter** with per-axis standard
deviation `s`: `E[exp(-2 (X²+Y²)/w²)] = 1/(1 + 4 s²/w²)`, which is at least the Jensen value
`exp(-4 s²/w²)` obtained by inserting the mean squared offset `2 s²`. -/
theorem jitter_mean_2d (s w : ℝ) (hs : 0 < s) (hw : 0 < w) :
    (∫ z : ℝ × ℝ, Real.exp (-2 * (z.1 ^ 2 + z.2 ^ 2) / w ^ 2) *
        (gaussDensity s z.1 * gaussDensity s z.2)) = 1 / (1 + 4 * s ^ 2 / w ^ 2) ∧
    Real.exp (-4 * s ^ 2 / w ^ 2) ≤ 1 / (1 + 4 * s ^ 2 / w ^ 2) := by
  have hx : 0 ≤ 4 * s ^ 2 / w ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hfun : ∀ z : ℝ × ℝ, Real.exp (-2 * (z.1 ^ 2 + z.2 ^ 2) / w ^ 2) *
        (gaussDensity s z.1 * gaussDensity s z.2) =
        (Real.exp (-2 * z.1 ^ 2 / w ^ 2) * gaussDensity s z.1) *
        (Real.exp (-2 * z.2 ^ 2 / w ^ 2) * gaussDensity s z.2) := by
      intro z
      have : Real.exp (-2 * (z.1 ^ 2 + z.2 ^ 2) / w ^ 2) =
          Real.exp (-2 * z.1 ^ 2 / w ^ 2) * Real.exp (-2 * z.2 ^ 2 / w ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    simp_rw [hfun]
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
        (fun x : ℝ => Real.exp (-2 * x ^ 2 / w ^ 2) * gaussDensity s x)
        (fun x : ℝ => Real.exp (-2 * x ^ 2 / w ^ 2) * gaussDensity s x),
      jitter_mean_1d s w hs hw]
    rw [Real.mul_self_sqrt (by positivity)]
  · have h := Real.add_one_le_exp (4 * s ^ 2 / w ^ 2)
    have e : Real.exp (-4 * s ^ 2 / w ^ 2) = (Real.exp (4 * s ^ 2 / w ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [e, one_div]
    apply inv_anti₀ (by positivity)
    linarith

end Jitter

end Formal.Physics.VoxelOptics
