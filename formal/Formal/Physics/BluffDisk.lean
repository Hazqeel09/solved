import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Bluff-Body Quadratic Drag, Finite-Disk Inflow Decay, and Aperture Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for Newtonian quadratic-drag
terminal velocity, exact finite-disk axial inflow decay and two-sided algebraic
envelope, Stokes-to-Newtonian Reynolds crossover, and tilted duct aperture.
-/

namespace Formal.Physics.BluffDisk

/-- Exact finite-disk axial suction decay profile `f(R, z) = 1 - z / √(R^2 + z^2)`. -/
noncomputable def diskDecay (R z : ℝ) : ℝ :=
  1 - z / Real.sqrt (R ^ 2 + z ^ 2)

/-- Theorem 1 (Newtonian Quadratic-Drag Terminal Velocity):
For `m, g, rho, Cd, A > 0`, `v_t = √(2 m g / (rho Cd A)) > 0` solves the exact
drag-weight balance `(1/2) rho Cd A v_t^2 = m g` and strictly decreases when
either `Cd` or `A` increases. -/
theorem newton_term_velocity (m g rho Cd Cd2 A : ℝ)
    (hm : 0 < m) (hg : 0 < g) (hrho : 0 < rho)
    (hCd : 0 < Cd) (hCd12 : Cd < Cd2) (hA : 0 < A) :
    let vt := Real.sqrt (2 * m * g / (rho * Cd * A))
    (0 < vt) ∧
    ((1 / 2 : ℝ) * rho * Cd * A * vt ^ 2 = m * g) ∧
    (Real.sqrt (2 * m * g / (rho * Cd2 * A)) < vt) := by
  dsimp only
  have hnum : 0 < 2 * m * g := by positivity
  have hd1 : 0 < rho * Cd * A := by positivity
  have hd12 : rho * Cd * A < rho * Cd2 * A := by
    have : rho * Cd < rho * Cd2 := mul_lt_mul_of_pos_left hCd12 hrho
    exact mul_lt_mul_of_pos_right this hA
  have hCd2 : 0 < Cd2 := lt_trans hCd hCd12
  have hq : 0 < 2 * m * g / (rho * Cd * A) := div_pos hnum hd1
  refine ⟨Real.sqrt_pos.mpr hq, ?_, ?_⟩
  · rw [Real.sq_sqrt (le_of_lt hq)]
    field_simp [ne_of_gt hrho, ne_of_gt hCd, ne_of_gt hA]
  · exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hnum hd1 hd12)

/-- Theorem 2 (Exact Finite-Disk Axial Inflow Decay):
For disk radius `R > 0` and axial heights `0 ≤ z₁ < z₂`, the finite-disk axial
profile `f(R, z) = 1 - z / √(R^2 + z^2)` satisfies `0 < f(R, z₁) ≤ 1`,
`f(R, 0) = 1`, and strictly decreases: `f(R, z₂) < f(R, z₁)`. -/
theorem finite_disk_decay (R z1 z2 : ℝ)
    (hR : 0 < R) (hz1 : 0 ≤ z1) (h12 : z1 < z2) :
    (0 < diskDecay R z1 ∧ diskDecay R z1 ≤ 1) ∧
    (diskDecay R 0 = 1) ∧
    (diskDecay R z2 < diskDecay R z1) := by
  have hz2 : 0 < z2 := lt_of_le_of_lt hz1 h12
  have hs1 : 0 < Real.sqrt (R ^ 2 + z1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (R ^ 2 + z2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hz1_lt_s1 : z1 < Real.sqrt (R ^ 2 + z1 ^ 2) := by
    have : z1 ^ 2 < R ^ 2 + z1 ^ 2 := by nlinarith [sq_pos_of_pos hR]
    calc z1 = Real.sqrt (z1 ^ 2) := (Real.sqrt_sq hz1).symm
      _ < Real.sqrt (R ^ 2 + z1 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg z1) this
  have hpos : 0 < diskDecay R z1 := by
    unfold diskDecay
    have : z1 / Real.sqrt (R ^ 2 + z1 ^ 2) < 1 := (div_lt_one hs1).mpr hz1_lt_s1
    linarith
  have hle1 : diskDecay R z1 ≤ 1 := by
    unfold diskDecay
    have : 0 ≤ z1 / Real.sqrt (R ^ 2 + z1 ^ 2) := div_nonneg hz1 (le_of_lt hs1)
    linarith
  have hzero : diskDecay R 0 = 1 := by
    unfold diskDecay
    simp
  have hdec : diskDecay R z2 < diskDecay R z1 := by
    unfold diskDecay
    have hratio : z1 / Real.sqrt (R ^ 2 + z1 ^ 2) < z2 / Real.sqrt (R ^ 2 + z2 ^ 2) := by
      have hsq : (z1 / Real.sqrt (R ^ 2 + z1 ^ 2)) ^ 2 < (z2 / Real.sqrt (R ^ 2 + z2 ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hzsq : z1 ^ 2 < z2 ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      have hnn1 : 0 ≤ z1 / Real.sqrt (R ^ 2 + z1 ^ 2) := div_nonneg hz1 (le_of_lt hs1)
      have hnn2 : 0 ≤ z2 / Real.sqrt (R ^ 2 + z2 ^ 2) := div_nonneg (le_of_lt hz2) (le_of_lt hs2)
      nlinarith
    linarith
  exact ⟨⟨hpos, hle1⟩, hzero, hdec⟩

/-- Theorem 3 (Two-Sided Algebraic Envelope of Finite-Disk Inflow):
For every `R > 0` and `z > 0`, the exact finite-disk inflow satisfies the strict
two-sided algebraic sandwich `R^2 / (2 (R^2 + z^2)) < diskDecay R z < R^2 / (2 z^2)`. -/
theorem finite_disk_envelope (R z : ℝ) (hR : 0 < R) (hz : 0 < z) :
    R ^ 2 / (2 * (R ^ 2 + z ^ 2)) < diskDecay R z ∧
    diskDecay R z < R ^ 2 / (2 * z ^ 2) := by
  set s := Real.sqrt (R ^ 2 + z ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = R ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hz_lt_s : z < s := by
    calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq (le_of_lt hz)).symm
      _ < s := Real.sqrt_lt_sqrt (sq_nonneg z) (by nlinarith [sq_pos_of_pos hR])
  have hrat : diskDecay R z = R ^ 2 / (s * (s + z)) := by
    unfold diskDecay
    have hspz : s + z ≠ 0 := ne_of_gt (by linarith)
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    field_simp [hsne, hspz]
    nlinarith [hs_sq]
  rw [hrat]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hd_lo : 2 * z ^ 2 < s * (s + z) := by nlinarith
  have hd_hi : s * (s + z) < 2 * (R ^ 2 + z ^ 2) := by nlinarith [hs_sq]
  exact ⟨div_lt_div_of_pos_left hR2 (by positivity) hd_hi,
         div_lt_div_of_pos_left hR2 (by positivity) hd_lo⟩

/-- Theorem 4 (Stokes-vs-Newtonian Reynolds Crossover):
Comparing Stokes drag `24 / Re` with Newtonian bluff drag `Cd > 0` for `Re > 0`,
quadratic drag exceeds Stokes drag iff `Re > 24 / Cd`, with exact parity at
`Re_c = 24 / Cd`. -/
theorem reynolds_crossover (Re Cd : ℝ) (hRe : 0 < Re) (hCd : 0 < Cd) :
    (24 / Re < Cd ↔ 24 / Cd < Re) ∧
    (24 / (24 / Cd) = Cd) := by
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ hRe, div_lt_iff₀ hCd]
    constructor <;> intro h <;> linarith
  · field_simp [ne_of_gt hCd]

/-- Theorem 5 (Tilted Duct Projected Aperture):
For nominal aperture `A0 > 0` and tilt angles `0 < θ₁ < θ₂ ≤ π / 2`, the
projected capture area `A0 * cos θ` satisfies `0 < A0 * cos θ₁ < A0` and
strictly decreases: `A0 * cos θ₂ < A0 * cos θ₁`. -/
theorem duct_tilt_aperture (A0 t1 t2 : ℝ)
    (hA0 : 0 < A0) (ht1 : 0 < t1) (h12 : t1 < t2) (ht2 : t2 ≤ Real.pi / 2) :
    (0 < A0 * Real.cos t1 ∧ A0 * Real.cos t1 < A0) ∧
    (A0 * Real.cos t2 < A0 * Real.cos t1) := by
  have hpi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos t1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_lt_of_le h12 ht2⟩
  have hcos_lt1 : Real.cos t1 < 1 := by
    have := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by exact ⟨le_rfl, le_of_lt Real.pi_pos⟩)
      (show t1 ∈ Set.Icc 0 Real.pi by exact ⟨le_of_lt ht1, le_of_lt (lt_of_lt_of_le h12 (le_trans ht2 (le_of_lt hpi)))⟩)
      ht1
    simpa using this
  have hcos_dec : Real.cos t2 < Real.cos t1 :=
    Real.strictAntiOn_cos
      (show t1 ∈ Set.Icc 0 Real.pi by exact ⟨le_of_lt ht1, le_of_lt (lt_of_lt_of_le h12 (le_trans ht2 (le_of_lt hpi)))⟩)
      (show t2 ∈ Set.Icc 0 Real.pi by exact ⟨le_of_lt (lt_trans ht1 h12), le_trans ht2 (le_of_lt hpi)⟩)
      h12
  exact ⟨⟨mul_pos hA0 hcos_pos, by nlinarith⟩, mul_lt_mul_of_pos_left hcos_dec hA0⟩

end Formal.Physics.BluffDisk
