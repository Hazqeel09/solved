import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Acoustic detection horizon, reaction window, and dipole scaling, and dipole scaling

Derivations under stated modelling assumptions: `1/r` decay from power conservation, a critical
approach speed for the reaction-window model, and the `ω⁶` dipole law from an oscillating-force model;
plus two elementary algebraic facts (`startle_horizon_eq`, `reaction_window_zero`).
Application framing is motivation only.
-/

namespace Formal.Physics.AcousticStealth

/-- **Theorem 1 (spherical `1/r` pressure decay from power conservation).**
Modelling assumption: a lossless spherical wave carries the same power through every sphere,
`4π r² p(r)² / (ρ c) = W`, with `ρ c > 0` the acoustic impedance (far-field intensity `p²/(ρ c)`).
Then, for positive pressure amplitudes, `p(r) = p(r₀) · (r₀ / r)`. -/
theorem spherical_decay_from_power (ρc : ℝ) (hρc : 0 < ρc) (p : ℝ → ℝ) (r r0 : ℝ)
    (hr : 0 < r) (hr0 : 0 < r0) (hp : 0 < p r) (hp0 : 0 < p r0)
    (hW : 4 * Real.pi * r ^ 2 * p r ^ 2 / ρc = 4 * Real.pi * r0 ^ 2 * p r0 ^ 2 / ρc) :
    p r = p r0 * (r0 / r) := by
  have hpi := Real.pi_pos
  have h1 : (r * p r) ^ 2 = (r0 * p r0) ^ 2 := by
    field_simp at hW
    linear_combination hW
  have h2 : r * p r = r0 * p r0 :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h1
  field_simp
  linarith

/-- **Theorem 2 (startle horizon; elementary algebra).**
For `p0, r0, pth, r > 0`, `p0 * (r0 / r) ≥ pth` iff `r ≤ Rs := r0 * (p0 / pth)`, and the
pressure at `Rs` equals `pth`. -/
theorem startle_horizon_eq (p0 r0 pth r : ℝ)
    (hp0 : 0 < p0) (hr0 : 0 < r0) (hpth : 0 < pth) (hr : 0 < r) :
    let Rs := r0 * (p0 / pth)
    (pth ≤ p0 * (r0 / r) ↔ r ≤ Rs) ∧
    (p0 * (r0 / Rs) = pth) := by
  dsimp only
  have hiff : pth ≤ p0 * (r0 / r) ↔ r ≤ r0 * (p0 / pth) := by
    rw [show p0 * (r0 / r) = (p0 * r0) / r by ring,
        show r0 * (p0 / pth) = (p0 * r0) / pth by ring,
        le_div_iff₀ hr, le_div_iff₀ hpth]
    constructor <;> intro h <;> linarith
  have heq : p0 * (r0 / (r0 * (p0 / pth))) = pth := by
    field_simp [ne_of_gt hp0, ne_of_gt hr0, ne_of_gt hpth]
  exact ⟨hiff, heq⟩

/-- **Theorem 2b (zero-displacement criterion; elementary algebra).**
For `vc > 0`: `Rs / vc ≤ tr ↔ Rs ≤ vc * tr`, and then `max (Rs / vc - tr) 0 = 0`. -/
theorem reaction_window_zero (Rs vc tr : ℝ) (hvc : 0 < vc) :
    (Rs / vc ≤ tr ↔ Rs ≤ vc * tr) ∧
    (Rs ≤ vc * tr → max (Rs / vc - tr) 0 = 0) := by
  have hiff : Rs / vc ≤ tr ↔ Rs ≤ vc * tr := by
    rw [div_le_iff₀ hvc]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_⟩
  intro hle
  have hdiv : Rs / vc ≤ tr := hiff.mpr hle
  exact max_eq_right (by linarith)

/-- **Theorem 3 (critical closing speed of the reaction-window race).**
Modelling assumptions: the target detects the source at distance `Rs > 0`, reacts after latency
`tr ≥ 0`, then accelerates sideways at constant `ae > 0`; the source approaches at constant speed
`v > 0`; the displacement criterion holds when the lateral displacement at the arrival time `Rs / v` exceeds a
displacement threshold `ρ > 0`. With `s = √(2ρ/ae)` and `v* = Rs / (tr + s)`:
(a) displacement `(1/2) ae (max (Rs/v - tr) 0)²` exceeds `ρ` iff `v < v*`;
(b) at `v = v*` the displacement equals `ρ` exactly. -/
theorem critical_approach_speed (Rs tr ae ρ v : ℝ) (hRs : 0 < Rs) (htr : 0 ≤ tr)
    (hae : 0 < ae) (hρ : 0 < ρ) (hv : 0 < v) :
    let s := Real.sqrt (2 * ρ / ae)
    let vstar := Rs / (tr + s)
    ((ρ < (1 / 2 : ℝ) * ae * (max (Rs / v - tr) 0) ^ 2 ↔ v < vstar) ∧
      (1 / 2 : ℝ) * ae * (max (Rs / vstar - tr) 0) ^ 2 = ρ) := by
  intro s vstar
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * ρ / ae := Real.sq_sqrt (by positivity)
  have hden : 0 < tr + s := by linarith
  have e : (1 / 2 : ℝ) * ae * (2 * ρ / ae) = ρ := by field_simp
  constructor
  · have hiff1 : ρ < (1 / 2 : ℝ) * ae * (max (Rs / v - tr) 0) ^ 2 ↔ s < max (Rs / v - tr) 0 := by
      have hm : 0 ≤ max (Rs / v - tr) 0 := le_max_right _ _
      constructor
      · intro h
        by_contra hc0
        have hc := not_lt.mp hc0
        have h1 : (max (Rs / v - tr) 0) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hm hc 2
        rw [hs2] at h1
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 * ae)
        linarith
      · intro h
        have h1 : s ^ 2 < (max (Rs / v - tr) 0) ^ 2 := pow_lt_pow_left₀ h hs.le (by norm_num)
        rw [hs2] at h1
        have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 1 / 2 * ae)
        linarith
    rw [hiff1]
    constructor
    · intro h
      have h' : s < Rs / v - tr := by
        rcases le_total (Rs / v - tr) 0 with h0 | h0
        · rw [max_eq_right h0] at h; linarith
        · rw [max_eq_left h0] at h; exact h
      have h3 : tr + s < Rs / v := by linarith
      rw [lt_div_iff₀ hv] at h3
      show v < Rs / (tr + s)
      rw [lt_div_iff₀ hden]; linarith
    · intro h
      have h3 : v * (tr + s) < Rs := by
        have := (lt_div_iff₀ hden).mp h; linarith
      have h' : tr + s < Rs / v := by rw [lt_div_iff₀ hv]; linarith
      rw [max_eq_left (by linarith)]
      linarith
  · have h3 : Rs / vstar - tr = s := by
      show Rs / (Rs / (tr + s)) - tr = s
      field_simp; ring
    rw [h3, max_eq_left hs.le, hs2]
    exact e

/-- **Theorem 4 (dipole radiated power scales as `ω⁶`, derived).**
Modelling assumptions (compact aerodynamic dipole, Curle 1955):
radiated power `P = ⟨Ḟ²⟩ / (12 π ρ c³)` and an oscillating force `F(t) = k ω² sin(ω t)`
(unsteady force `∝ ρ U² A` with speed `U ∝ ω`). Then the period average of `Ḟ²` is
`k² ω⁶ / 2`, i.e. `P = k² ω⁶ / (24 π ρ c³)`. -/
theorem dipole_power_sixth (k ω ρ c : ℝ) (hω : 0 < ω) :
    let F : ℝ → ℝ := fun t => k * ω ^ 2 * Real.sin (ω * t)
    let T := 2 * Real.pi / ω
    ((1 / T) * ∫ t in (0 : ℝ)..T, (deriv F t) ^ 2) / (12 * Real.pi * ρ * c ^ 3) =
      k ^ 2 * ω ^ 6 / (24 * Real.pi * ρ * c ^ 3) := by
  intro F T
  have hd : ∀ t, deriv F t = k * ω ^ 2 * (ω * Real.cos (ω * t)) := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ω * t) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 := (h1.sin).const_mul (k * ω ^ 2)
    simpa [F, mul_comm] using h2.deriv
  have hint : ∫ t in (0 : ℝ)..T, (deriv F t) ^ 2 = (k * ω ^ 3) ^ 2 * (Real.pi / ω) := by
    have h5 : ∀ t, (deriv F t) ^ 2 = (k * ω ^ 3) ^ 2 * Real.cos (ω * t) ^ 2 := by
      intro t; rw [hd]; ring
    simp_rw [h5]
    rw [intervalIntegral.integral_const_mul]
    have hc : ∫ t in (0 : ℝ)..T, Real.cos (ω * t) ^ 2 = Real.pi / ω := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hω.ne']
      simp only [mul_zero, integral_cos_sq]
      have hT : ω * T = 2 * Real.pi := by simp only [T]; field_simp
      rw [hT]
      simp [Real.sin_two_pi, Real.cos_two_pi]
      field_simp
    rw [hc]
  rw [hint]
  simp only [T]
  rcases eq_or_ne (12 * Real.pi * ρ * c ^ 3) 0 with h | h
  · simp [h, show 24 * Real.pi * ρ * c ^ 3 = 2 * (12 * Real.pi * ρ * c ^ 3) by ring]
  · have hpi := Real.pi_pos
    have h24 : 24 * Real.pi * ρ * c ^ 3 ≠ 0 := by
      intro h'; apply h; linarith
    field_simp
    ring

/-- **Corollary of Theorem 4 (halving the angular speed).** With `P(ω) = k² ω⁶ / (24 π ρ c³)`,
`P(ω/2) = P(ω) / 64` and `P(α ω) = α⁶ P(ω)`. -/
theorem dipole_power_scaling (k ω ρ c α : ℝ) :
    k ^ 2 * (ω / 2) ^ 6 / (24 * Real.pi * ρ * c ^ 3) =
        (k ^ 2 * ω ^ 6 / (24 * Real.pi * ρ * c ^ 3)) / 64 ∧
    k ^ 2 * (α * ω) ^ 6 / (24 * Real.pi * ρ * c ^ 3) =
        α ^ 6 * (k ^ 2 * ω ^ 6 / (24 * Real.pi * ρ * c ^ 3)) := by
  constructor <;> ring

end Formal.Physics.AcousticStealth
