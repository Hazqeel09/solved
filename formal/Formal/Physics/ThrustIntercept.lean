import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Underactuated Thrust-Vectoring Pareto Envelopes, Attitude Lag, and Ceiling-Suction Walls

Five exact nonlinear flight-mechanics and underactuated control theorems:
1. `thrust_tilt_pareto`: Coupled climb–lateral acceleration Pareto ceiling
   `a_xy ≤ min (√(a_max^2 - (g + a_z)^2)) ((g + a_z) tan θ_max)` with strict climb-vs-jink
   trade-off (increasing `a_z` strictly shrinks the thrust-circle lateral envelope).
2. `slew_miss_penalty`: Reversing tilt from `+θ` to `-θ` at bounded angular rate `ω_max` adds
   irreducible slew time `τ_slew = 2 θ / ω_max` and exact extra evasive miss
   `(1/2) a_e ((τ + τ_slew)^2 - τ^2) = a_e τ τ_slew + (1/2) a_e τ_slew^2 > 0`.
3. `hover_sprint_twr`: Sustaining level lateral acceleration `a_xy` (`a_z ≥ 0`) mandates
   thrust-to-weight ratio `a_max / g ≥ √(1 + (a_xy / g)^2)` and `a_max / g ≥ 1 / cos θ`.
4. `ceiling_suction_wall`: Under Cheeseman–Bennett image-sink suction
   `s(z_c) = c_s / (1 + (z_c / R)^2)` and idle thrust ratio `r_idle = T_min / (m g) ∈ (0, 1)`,
   downward escape acceleration stays strictly positive iff
   `c_s / ((1 - r_idle) / r_idle) - 1 < (z_c / R)^2`, while climb thrust `r_T > 1 / (1 + s(z_c))`
   causes runaway upward attraction.
5. `tilted_inflow_cone`: Axial inflow normal to a rotor tilted by `θ ∈ [0, π/2)` satisfies
   `V_z cos θ + V_x sin θ > 0 ↔ V_z + V_x tan θ > 0`.
-/

namespace Formal.Physics.ThrustIntercept

/-- **Theorem 1 (Coupled Thrust–Tilt Acceleration Pareto Envelope & Monotonic Trade-Off).**
For `0 < g < a_max`, thrust acceleration `0 ≤ a_T ≤ a_max`, tilt `0 ≤ θ ≤ θ_max < π / 2`,
vertical climb `a_z = a_T cos θ - g ≥ 0`, and lateral acceleration `a_xy = a_T sin θ`:
(a) Feasibility wall: `a_z ≤ a_max - g`;
(b) Thrust-circle ceiling: `a_xy ≤ √(a_max^2 - (g + a_z)^2)`;
(c) Tilt-cone ceiling: `a_xy ≤ (g + a_z) * tan θ_max`;
(d) Monotonic trade-off: for `0 ≤ a_z₁ < a_z₂ ≤ a_max - g`,
    `√(a_max^2 - (g + a_z₂)^2) < √(a_max^2 - (g + a_z₁)^2)`. -/
theorem thrust_tilt_pareto {g amax aT θ θmax az₁ az₂ : ℝ}
    (hg : 0 < g) (haT0 : 0 ≤ aT) (haT : aT ≤ amax)
    (hθ0 : 0 ≤ θ) (hθm : θ ≤ θmax) (hθpi : θmax < Real.pi / 2)
    (haz : 0 ≤ aT * Real.cos θ - g)
    (hz1 : 0 ≤ az₁) (hz12 : az₁ < az₂) (hz2 : az₂ ≤ amax - g) :
    let az : ℝ := aT * Real.cos θ - g
    let axy : ℝ := aT * Real.sin θ
    az ≤ amax - g ∧
      axy ≤ Real.sqrt (amax ^ 2 - (g + az) ^ 2) ∧
      axy ≤ (g + az) * Real.tan θmax ∧
      Real.sqrt (amax ^ 2 - (g + az₂) ^ 2) < Real.sqrt (amax ^ 2 - (g + az₁) ^ 2) := by
  intro az axy
  have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_lt hθm hθpi
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hgaz : g + az = aT * Real.cos θ := by dsimp [az]; ring
  have hfeas : az ≤ amax - g := by
    have : aT * Real.cos θ ≤ amax * 1 := by nlinarith
    dsimp [az]; linarith
  have hcircle : axy ≤ Real.sqrt (amax ^ 2 - (g + az) ^ 2) := by
    have hsq_le : axy ^ 2 ≤ amax ^ 2 - (g + az) ^ 2 := by
      rw [hgaz]; dsimp [axy]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hsum : (aT * Real.sin θ) ^ 2 + (aT * Real.cos θ) ^ 2 = aT ^ 2 := by
        calc (aT * Real.sin θ) ^ 2 + (aT * Real.cos θ) ^ 2
            = aT ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = aT ^ 2 := by rw [hsc, mul_one]
      have haTsq : aT ^ 2 ≤ amax ^ 2 := pow_le_pow_left₀ haT0 haT 2
      linarith
    have haxy_nn : 0 ≤ axy := mul_nonneg haT0 hsin_nn
    calc axy = Real.sqrt (axy ^ 2) := (Real.sqrt_sq haxy_nn).symm
      _ ≤ Real.sqrt (amax ^ 2 - (g + az) ^ 2) := Real.sqrt_le_sqrt hsq_le
  have hcone : axy ≤ (g + az) * Real.tan θmax := by
    rw [hgaz]; dsimp [axy]
    have htan_mono : Real.tan θ ≤ Real.tan θmax := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith [Real.pi_pos], hθ_lt⟩
      · exact ⟨by linarith [Real.pi_pos], hθpi⟩
      · exact hθm
    have htan_eq : aT * Real.sin θ = (aT * Real.cos θ) * Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [ne_of_gt hcos_pos]
    rw [htan_eq]
    exact mul_le_mul_of_nonneg_left htan_mono (by linarith)
  have hstrict : Real.sqrt (amax ^ 2 - (g + az₂) ^ 2) < Real.sqrt (amax ^ 2 - (g + az₁) ^ 2) := by
    have h1 : 0 ≤ amax ^ 2 - (g + az₂) ^ 2 := by nlinarith
    have h2 : amax ^ 2 - (g + az₂) ^ 2 < amax ^ 2 - (g + az₁) ^ 2 := by nlinarith
    exact Real.sqrt_lt_sqrt h1 h2
  exact ⟨hfeas, hcircle, hcone, hstrict⟩

/-- **Theorem 2 (Minimum-Time Attitude Reorientation & Irreducible Blind-Lag Miss Inflation).**
Reversing lateral tilt from `+θ` to `-θ` (`θ > 0`) at rate limit `ω_max > 0` requires minimum slew
time `τ_slew = 2 θ / ω_max`, inflating evasive miss distance by exact positive increment
`Δd_slew = (1 / 2) a_e ((τ + τ_slew)^2 - τ^2) = a_e τ τ_slew + (1 / 2) a_e τ_slew^2 > 0`. -/
theorem slew_miss_penalty {θ ωmax τ ae : ℝ}
    (hθ : 0 < θ) (hω : 0 < ωmax) (hτ : 0 ≤ τ) (hae : 0 < ae) :
    let τslew : ℝ := 2 * θ / ωmax
    let Δd : ℝ := (1 / 2 : ℝ) * ae * ((τ + τslew) ^ 2 - τ ^ 2)
    0 < τslew ∧
      Δd = ae * τ * τslew + (1 / 2 : ℝ) * ae * τslew ^ 2 ∧
      0 < Δd := by
  intro τslew Δd
  have hslew : 0 < τslew := by dsimp [τslew]; positivity
  have hid : Δd = ae * τ * τslew + (1 / 2 : ℝ) * ae * τslew ^ 2 := by dsimp [Δd]; ring
  have hpos : 0 < Δd := by rw [hid]; positivity
  exact ⟨hslew, hid, hpos⟩

/-- **Theorem 3 (Hover-to-Sprint Thrust-to-Weight Margin Wall).**
Sustaining level flight (`a_T cos θ ≥ g`) with lateral acceleration `a_xy = a_T sin θ` under
`0 ≤ a_T ≤ a_max`, `g > 0`, and `0 ≤ θ < π / 2` requires BOTH:
(a) `√(1 + (a_xy / g)^2) ≤ a_max / g`;
(b) `1 / cos θ ≤ a_max / g`. -/
theorem hover_sprint_twr {g amax aT θ : ℝ}
    (hg : 0 < g) (haT0 : 0 ≤ aT) (haT : aT ≤ amax)
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2) (hlevel : g ≤ aT * Real.cos θ) :
    let axy : ℝ := aT * Real.sin θ
    Real.sqrt (1 + (axy / g) ^ 2) ≤ amax / g ∧ 1 / Real.cos θ ≤ amax / g := by
  intro axy
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have hamax_pos : 0 < amax := by nlinarith [Real.cos_le_one θ]
  have h1 : Real.sqrt (1 + (axy / g) ^ 2) ≤ amax / g := by
    have hsq : 1 + (axy / g) ^ 2 ≤ (amax / g) ^ 2 := by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hcos_sq : g ^ 2 ≤ (aT * Real.cos θ) ^ 2 := pow_le_pow_left₀ (le_of_lt hg) hlevel 2
      have hsum : g ^ 2 + axy ^ 2 ≤ aT ^ 2 := by
        dsimp [axy]
        have : (aT * Real.cos θ) ^ 2 + (aT * Real.sin θ) ^ 2 = aT ^ 2 := by
          calc (aT * Real.cos θ) ^ 2 + (aT * Real.sin θ) ^ 2
              = aT ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
            _ = aT ^ 2 := by rw [hsc, mul_one]
        linarith
      have haTsq : aT ^ 2 ≤ amax ^ 2 := pow_le_pow_left₀ haT0 haT 2
      have hdiv : (g ^ 2 + axy ^ 2) / g ^ 2 ≤ amax ^ 2 / g ^ 2 :=
        div_le_div_of_nonneg_right (le_trans hsum haTsq) (sq_nonneg g)
      have hlhs : (g ^ 2 + axy ^ 2) / g ^ 2 = 1 + (axy / g) ^ 2 := by
        field_simp [ne_of_gt hg]
      have hrhs : amax ^ 2 / g ^ 2 = (amax / g) ^ 2 := by ring
      linarith
    calc Real.sqrt (1 + (axy / g) ^ 2) ≤ Real.sqrt ((amax / g) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = amax / g := Real.sqrt_sq (div_nonneg (le_of_lt hamax_pos) (le_of_lt hg))
  have h2 : 1 / Real.cos θ ≤ amax / g := by
    rw [div_le_div_iff₀ hcos_pos hg]
    have : aT * Real.cos θ ≤ amax * Real.cos θ := mul_le_mul_of_nonneg_right haT (le_of_lt hcos_pos)
    linarith
  exact ⟨h1, h2⟩

/-- **Theorem 4 (Ceiling-Suction Stick-Escape Boundary & Runaway Attraction).**
Under Cheeseman–Bennett image-sink suction `s(z_c) = c_s / (1 + (z_c / R)^2)` (`c_s > 0, R > 0`),
gravity `g > 0`, and idle thrust-to-weight ratio `0 < r_idle < 1`:
(a) Downward escape acceleration `g * (1 - (1 + s(z_c)) * r_idle)` is strictly positive iff
    `c_s / ((1 - r_idle) / r_idle) - 1 < (z_c / R)^2`;
(b) At active thrust ratio `r_T > 1 / (1 + s(z_c))`, net vertical acceleration
    `g * ((1 + s(z_c)) * r_T - 1)` is strictly positive (runaway upward attraction). -/
theorem ceiling_suction_wall {g cs R zc ridle rT : ℝ}
    (hg : 0 < g) (hcs : 0 < cs) (_hR : 0 < R) (hr0 : 0 < ridle) (hr1 : ridle < 1) :
    let s : ℝ := cs / (1 + (zc / R) ^ 2)
    (0 < g * (1 - (1 + s) * ridle) ↔ cs / ((1 - ridle) / ridle) - 1 < (zc / R) ^ 2) ∧
    (1 / (1 + s) < rT → 0 < g * ((1 + s) * rT - 1)) := by
  intro s
  have hden : 0 < 1 + (zc / R) ^ 2 := by positivity
  have hs_pos : 0 < s := div_pos hcs hden
  have h1ps : 0 < 1 + s := by linarith
  have hkap : 0 < (1 - ridle) / ridle := div_pos (by linarith) hr0
  constructor
  · constructor
    · intro hpos
      have h1 : 0 < 1 - (1 + s) * ridle := pos_of_mul_pos_right hpos (le_of_lt hg)
      have hs_lt : s < (1 - ridle) / ridle := by
        rw [lt_div_iff₀ hr0]; linarith
      dsimp [s] at hs_lt
      have hmul : cs < ((1 - ridle) / ridle) * (1 + (zc / R) ^ 2) := by
        rw [div_lt_iff₀ hden] at hs_lt; linarith
      have hdiv : cs / ((1 - ridle) / ridle) < 1 + (zc / R) ^ 2 := by
        rw [div_lt_iff₀ hkap]; linarith
      linarith
    · intro hgt
      have hdiv : cs / ((1 - ridle) / ridle) < 1 + (zc / R) ^ 2 := by linarith
      have hmul : cs < (1 + (zc / R) ^ 2) * ((1 - ridle) / ridle) := by
        rw [div_lt_iff₀ hkap] at hdiv; linarith
      have hs_lt : s < (1 - ridle) / ridle := by
        dsimp [s]; rw [div_lt_iff₀ hden]; linarith
      have h1 : (1 + s) * ridle < 1 := by
        rw [lt_div_iff₀ hr0] at hs_lt; linarith
      exact mul_pos hg (by linarith)
  · intro hrT
    have h1 : 1 < (1 + s) * rT := by
      rw [div_lt_iff₀ h1ps] at hrT; linarith
    exact mul_pos hg (by linarith)

/-- **Theorem 5 (Maximum Tilted-Inflow Lateral-Sweep Suction Cone).**
For rotor tilt `θ ∈ [0, π / 2)` (`cos θ > 0`) and body velocity `(V_x, V_z)`, the axial flow
component normal to the rotor disc `V_⊥ = V_z cos θ + V_x sin θ` stays strictly in the
upward-suction regime (`0 < V_⊥`) iff `0 < V_z + V_x tan θ`. -/
theorem tilted_inflow_cone {θ Vx Vz : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2) :
    0 < Vz * Real.cos θ + Vx * Real.sin θ ↔ 0 < Vz + Vx * Real.tan θ := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have hfact : Vz * Real.cos θ + Vx * Real.sin θ = (Vz + Vx * Real.tan θ) * Real.cos θ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt hcos_pos]
  rw [hfact]
  exact mul_pos_iff_of_pos_right hcos_pos

end Formal.Physics.ThrustIntercept
