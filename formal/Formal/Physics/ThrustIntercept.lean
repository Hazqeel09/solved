import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Formal.Physics.DelayIntercept

/-!
# Rate-limited tilt reach for an underactuated body, with elementary thrust-vectoring lemmas

Motivation (only): a thrust-vectored body must tilt to accelerate laterally, and tilting is
rate-limited, which restricts where it can be after a window of length `τ`.

## Main results (section `TiltReach`)
Lateral motion `x'' = φ(θ(t))` (`φ` monotone on `[-c, c]`), tilt history `θ` with `θ(0) = θ₀`,
`|θ| ≤ c`, `θ` `ω`-Lipschitz.
* `tilt_reach_extremes`: the fastest-increase `min (θ₀ + ω s) c` and fastest-decrease
  `max (θ₀ - ω s) (-c)` histories are admissible and every admissible history ends between
  their endpoints.
* `tilt_blind_miss_floor`: the exact worst-case blind-window lateral miss against a committed
  position `y` is `max |y - Xhi| |y - Xlo|`, attained; the minimum over `y` is `(Xhi - Xlo)/2`,
  attained at the midpoint.
* `tilt_reach_width_le`: the width is at most that of an instantaneous-tilt body.
* `altitude_hold_lateral`, `altitude_hold_thrust_le`, `gtan_monotoneOn`: for altitude hold
  (`T cos θ = g`) the lateral acceleration is `φ(θ) = g tan θ`, admissible when
  `|θ| ≤ arccos (g / a_max)`; `g tan` is monotone on `[-c, c]`, `c < π/2`.

## Elementary lemmas (kept, relabelled)
1. `thrust_tilt_pareto`: thrust-circle and tilt-cone ceilings on lateral acceleration and the
   strict monotone trade-off with climb acceleration.
2. `slew_miss_penalty`: algebraic identity for `(1/2) a_e ((τ + τ_slew)^2 - τ^2)` with
   `τ_slew = 2 θ / ω_max` taken as given (modelling assumption; the minimum slew time is not
   proved there).
3. `hover_sprint_twr`: thrust-to-weight bounds for level flight with lateral acceleration.
4. `ceiling_suction_wall`: algebra for an assumed image-sink suction model
   `s(z_c) = c_s / (1 + (z_c / R)^2)` (a hypothesis, not a cited law).
5. `tilted_inflow_cone`: `V_z cos θ + V_x sin θ > 0 ↔ V_z + V_x tan θ > 0` for `cos θ > 0`.
-/

namespace Formal.Physics.ThrustIntercept

/-- **Lemma 1 (thrust-circle and tilt-cone bounds on lateral acceleration; strict decrease of the circle bound in climb acceleration).**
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

/-- **Lemma 2 (algebraic identity).**
For `θ, ω_max, a_e > 0` and `τ ≥ 0`, define `τ_slew := 2 θ / ω_max` (a definition here; no minimality
or physical claim). Then `τ_slew > 0` and
`(1/2) a_e ((τ + τ_slew)^2 - τ^2) = a_e τ τ_slew + (1/2) a_e τ_slew^2 > 0`. -/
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

/-- **Lemma 3 (necessary thrust-to-weight bounds for level flight with lateral acceleration).**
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

/-- **Lemma 4 (algebra of an assumed suction model).**
Under the assumed image-sink suction model (hypothesis, not a cited law) `s(z_c) = c_s / (1 + (z_c / R)^2)` (`c_s > 0, R > 0`),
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

/-- **Lemma 5 (tilted-inflow sign equivalence).**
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

section TiltReach

open Formal.Physics.DelayIntercept MeasureTheory

/-- Admissible tilt histories on `[0, τ]` for a body whose attitude (tilt angle `θ`) is
rate-limited and range-limited: `θ(0) = θ₀`, `|θ(s)| ≤ c`, `θ` is `ω`-Lipschitz, and the lateral
acceleration `φ ∘ θ` is interval-integrable. -/
def TiltAdmissible (φ : ℝ → ℝ) (ω c θ0 τ : ℝ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = θ0 ∧ (∀ s ∈ Set.Icc 0 τ, |θ s| ≤ c) ∧
    (∀ s ∈ Set.Icc 0 τ, ∀ t ∈ Set.Icc 0 τ, |θ t - θ s| ≤ ω * |t - s|) ∧
    IntervalIntegrable (fun s => φ (θ s)) volume 0 τ

/-- Fastest admissible tilt increase: `min (θ₀ + ω s) c`. -/
def tiltHi (ω c θ0 s : ℝ) : ℝ := min (θ0 + ω * s) c

/-- Fastest admissible tilt decrease: `max (θ₀ - ω s) (-c)`. -/
def tiltLo (ω c θ0 s : ℝ) : ℝ := max (θ0 - ω * s) (-c)

theorem tilt_between {φ : ℝ → ℝ} {ω c θ0 τ : ℝ} {θ : ℝ → ℝ} (h : TiltAdmissible φ ω c θ0 τ θ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 τ) :
    tiltLo ω c θ0 s ≤ θ s ∧ θ s ≤ tiltHi ω c θ0 s := by
  obtain ⟨h0, hb, hL, -⟩ := h
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hs.1.trans hs.2⟩
  have := hL 0 h0mem s hs
  rw [h0, sub_zero, abs_of_nonneg hs.1] at this
  have hb' := abs_le.mp (hb s hs)
  have h1 := abs_le.mp this
  exact ⟨max_le (by linarith [h1.1]) (by linarith [hb'.1]),
    le_min (by linarith [h1.2]) hb'.2⟩

theorem tiltHi_mem {ω c θ0 : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c) {s : ℝ} (hs : 0 ≤ s) :
    -c ≤ tiltHi ω c θ0 s ∧ tiltHi ω c θ0 s ≤ c := by
  have h := abs_le.mp hθ0
  exact ⟨le_min (by nlinarith) (by linarith), min_le_right _ _⟩

theorem tiltLo_mem {ω c θ0 : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c) {s : ℝ} (hs : 0 ≤ s) :
    -c ≤ tiltLo ω c θ0 s ∧ tiltLo ω c θ0 s ≤ c := by
  have h := abs_le.mp hθ0
  exact ⟨le_max_right _ _, max_le (by nlinarith) (by linarith)⟩

/-- The fastest-increase tilt is admissible (for monotone `φ` on `[-c, c]`). -/
theorem tiltHi_admissible {φ : ℝ → ℝ} {ω c θ0 τ : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c) (hτ : 0 ≤ τ)
    (hφ : MonotoneOn φ (Set.Icc (-c) c)) :
    TiltAdmissible φ ω c θ0 τ (tiltHi ω c θ0) := by
  have h := abs_le.mp hθ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [tiltHi, min_eq_left h.2]
  · intro s hs
    have := tiltHi_mem hω hθ0 hs.1
    exact abs_le.mpr this
  · intro s _ t _
    unfold tiltHi
    have := abs_min_sub_min_le_max (θ0 + ω * t) c (θ0 + ω * s) c
    simp only [sub_self, abs_zero] at this
    have h2 : |θ0 + ω * t - (θ0 + ω * s)| = ω * |t - s| := by
      rw [show θ0 + ω * t - (θ0 + ω * s) = ω * (t - s) by ring, abs_mul, abs_of_nonneg hω]
    rw [h2] at this
    exact this.trans (max_le le_rfl (by positivity))
  · apply MonotoneOn.intervalIntegrable
    intro s hs t ht hst
    rw [Set.uIcc_of_le hτ] at hs ht
    have hm1 := tiltHi_mem hω hθ0 hs.1
    have hm2 := tiltHi_mem hω hθ0 ht.1
    exact hφ ⟨hm1.1, hm1.2⟩ ⟨hm2.1, hm2.2⟩ (min_le_min (by nlinarith) le_rfl)

/-- The fastest-decrease tilt is admissible (for monotone `φ` on `[-c, c]`). -/
theorem tiltLo_admissible {φ : ℝ → ℝ} {ω c θ0 τ : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c) (hτ : 0 ≤ τ)
    (hφ : MonotoneOn φ (Set.Icc (-c) c)) :
    TiltAdmissible φ ω c θ0 τ (tiltLo ω c θ0) := by
  have h := abs_le.mp hθ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [tiltLo, max_eq_left (by linarith [h.1] : -c ≤ θ0)]
  · intro s hs
    exact abs_le.mpr (tiltLo_mem hω hθ0 hs.1)
  · intro s _ t _
    unfold tiltLo
    have := abs_max_sub_max_le_max (θ0 - ω * t) (-c) (θ0 - ω * s) (-c)
    simp only [sub_self, abs_zero] at this
    have h2 : |θ0 - ω * t - (θ0 - ω * s)| = ω * |t - s| := by
      rw [show θ0 - ω * t - (θ0 - ω * s) = -(ω * (t - s)) by ring, abs_neg, abs_mul,
        abs_of_nonneg hω]
    rw [h2] at this
    exact this.trans (max_le le_rfl (by positivity))
  · apply AntitoneOn.intervalIntegrable
    intro s hs t ht hst
    rw [Set.uIcc_of_le hτ] at hs ht
    have hm1 := tiltLo_mem hω hθ0 hs.1
    have hm2 := tiltLo_mem hω hθ0 ht.1
    exact hφ ⟨hm2.1, hm2.2⟩ ⟨hm1.1, hm1.2⟩ (max_le_max (by nlinarith) le_rfl)

/-- **Extreme lateral endpoints under rate-limited tilt.**
Let `φ` be monotone on `[-c, c]`, `ω ≥ 0`, `|θ₀| ≤ c`, `τ ≥ 0`. The lateral motion is
`x'' = φ(θ(t))` with `θ` an admissible tilt history. Then the fastest-increase and
fastest-decrease histories are admissible and every admissible history ends between their
endpoints:
`pos x₀ v₀ (φ ∘ tiltLo) τ ≤ pos x₀ v₀ (φ ∘ θ) τ ≤ pos x₀ v₀ (φ ∘ tiltHi) τ`. -/
theorem tilt_reach_extremes {φ : ℝ → ℝ} {ω c θ0 τ : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c)
    (hτ : 0 ≤ τ) (hφ : MonotoneOn φ (Set.Icc (-c) c)) (x0 v0 : ℝ) :
    TiltAdmissible φ ω c θ0 τ (tiltHi ω c θ0) ∧ TiltAdmissible φ ω c θ0 τ (tiltLo ω c θ0) ∧
      ∀ θ : ℝ → ℝ, TiltAdmissible φ ω c θ0 τ θ →
        pos x0 v0 (fun s => φ (tiltLo ω c θ0 s)) τ ≤ pos x0 v0 (fun s => φ (θ s)) τ ∧
        pos x0 v0 (fun s => φ (θ s)) τ ≤ pos x0 v0 (fun s => φ (tiltHi ω c θ0 s)) τ := by
  have hHi := tiltHi_admissible (φ := φ) hω hθ0 hτ hφ
  have hLo := tiltLo_admissible (φ := φ) hω hθ0 hτ hφ
  refine ⟨hHi, hLo, fun θ hθ => ⟨?_, ?_⟩⟩
  · refine pos_mono hτ hLo.2.2.2 hθ.2.2.2 (fun s hs => ?_) x0 v0
    have hb := abs_le.mp (hθ.2.1 s hs)
    exact hφ (tiltLo_mem hω hθ0 hs.1) ⟨hb.1, hb.2⟩ (tilt_between hθ hs).1
  · refine pos_mono hτ hθ.2.2.2 hHi.2.2.2 (fun s hs => ?_) x0 v0
    have hb := abs_le.mp (hθ.2.1 s hs)
    exact hφ ⟨hb.1, hb.2⟩ (tiltHi_mem hω hθ0 hs.1) (tilt_between hθ hs).2

/-- **Exact blind-window lateral miss floor for a rate-limited tilting body.**
With `Xhi, Xlo` the extreme endpoints of `tilt_reach_extremes`, for every committed lateral
position `y`: the worst admissible tilt history gives miss exactly `max |y - Xhi| |y - Xlo|`
(upper bound for all histories, attained by `tiltHi` or `tiltLo`); this is `≥ (Xhi - Xlo)/2` for
every `y`, with equality at the midpoint `y = (Xhi + Xlo)/2`. -/
theorem tilt_blind_miss_floor {φ : ℝ → ℝ} {ω c θ0 τ : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c)
    (hτ : 0 ≤ τ) (hφ : MonotoneOn φ (Set.Icc (-c) c)) (x0 v0 : ℝ) :
    let Xhi := pos x0 v0 (fun s => φ (tiltHi ω c θ0 s)) τ
    let Xlo := pos x0 v0 (fun s => φ (tiltLo ω c θ0 s)) τ
    (∀ y : ℝ, ∀ θ : ℝ → ℝ, TiltAdmissible φ ω c θ0 τ θ →
        |y - pos x0 v0 (fun s => φ (θ s)) τ| ≤ max |y - Xhi| |y - Xlo|) ∧
    (∀ y : ℝ, ∃ θ : ℝ → ℝ, TiltAdmissible φ ω c θ0 τ θ ∧
        |y - pos x0 v0 (fun s => φ (θ s)) τ| = max |y - Xhi| |y - Xlo|) ∧
    Xlo ≤ Xhi ∧
    (∀ y : ℝ, (Xhi - Xlo) / 2 ≤ max |y - Xhi| |y - Xlo|) ∧
    max |(Xhi + Xlo) / 2 - Xhi| |(Xhi + Xlo) / 2 - Xlo| = (Xhi - Xlo) / 2 := by
  intro Xhi Xlo
  obtain ⟨hHi, hLo, hext⟩ := tilt_reach_extremes (φ := φ) hω hθ0 hτ hφ x0 v0
  have hle : Xlo ≤ Xhi := (hext _ hHi).1
  refine ⟨?_, ?_, hle, ?_, ?_⟩
  · intro y θ hθ
    obtain ⟨h1, h2⟩ := hext θ hθ
    rcases le_total 0 (y - pos x0 v0 (fun s => φ (θ s)) τ) with h | h
    · rw [abs_of_nonneg h]
      exact le_trans (by linarith [h1]) ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_nonpos h]
      refine le_trans ?_ ((neg_le_abs _).trans (le_max_left _ _))
      linarith [h2]
  · intro y
    rcases le_total |y - Xlo| |y - Xhi| with h | h
    · exact ⟨_, hHi, by rw [max_eq_left h]⟩
    · exact ⟨_, hLo, by rw [max_eq_right h]⟩
  · intro y
    have h1 : Xhi - Xlo ≤ |y - Xlo| + |y - Xhi| := by
      calc Xhi - Xlo = (y - Xlo) - (y - Xhi) := by ring
        _ ≤ |y - Xlo| + |y - Xhi| := by
          linarith [le_abs_self (y - Xlo), neg_abs_le (y - Xhi)]
    linarith [le_max_left |y - Xhi| |y - Xlo|, le_max_right |y - Xhi| |y - Xlo|]
  · have e1 : |(Xhi + Xlo) / 2 - Xhi| = (Xhi - Xlo) / 2 := by
      rw [show (Xhi + Xlo) / 2 - Xhi = -((Xhi - Xlo) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    have e2 : |(Xhi + Xlo) / 2 - Xlo| = (Xhi - Xlo) / 2 := by
      rw [show (Xhi + Xlo) / 2 - Xlo = (Xhi - Xlo) / 2 by ring, abs_of_nonneg (by linarith)]
    rw [e1, e2, max_self]

/-- **Rate limits never enlarge the reach.** The distance between the extremal endpoints is at most that of
an instantaneous-tilt body, `(φ c - φ (-c)) τ² / 2`. -/
theorem tilt_reach_width_le {φ : ℝ → ℝ} {ω c θ0 τ : ℝ} (hω : 0 ≤ ω) (hθ0 : |θ0| ≤ c)
    (hτ : 0 ≤ τ) (hφ : MonotoneOn φ (Set.Icc (-c) c)) (x0 v0 : ℝ) :
    pos x0 v0 (fun s => φ (tiltHi ω c θ0 s)) τ - pos x0 v0 (fun s => φ (tiltLo ω c θ0 s)) τ ≤
      (φ c - φ (-c)) * τ ^ 2 / 2 := by
  obtain ⟨hHi, hLo, -⟩ := tilt_reach_extremes (φ := φ) hω hθ0 hτ hφ x0 v0
  have hc : 0 ≤ c := (abs_nonneg _).trans hθ0
  have hcm : (-c) ∈ Set.Icc (-c) c := ⟨le_rfl, by linarith⟩
  have hcp : c ∈ Set.Icc (-c) c := ⟨by linarith, le_rfl⟩
  have u1 := pos_mono hτ hHi.2.2.2 (intervalIntegrable_const (c := φ c))
    (fun s hs => hφ (tiltHi_mem hω hθ0 hs.1) hcp (tiltHi_mem hω hθ0 hs.1).2) x0 v0
  have u2 := pos_mono hτ (intervalIntegrable_const (c := φ (-c))) hLo.2.2.2
    (fun s hs => hφ hcm (tiltLo_mem hω hθ0 hs.1) (tiltLo_mem hω hθ0 hs.1).1) x0 v0
  rw [pos_const] at u1 u2
  simp only [smul_eq_mul] at u1 u2
  nlinarith [u1, u2]

/-- Altitude-holding thrust: if `T cos θ = g` and `cos θ > 0`, the lateral acceleration is
`T sin θ = g tan θ`. -/
theorem altitude_hold_lateral {T g θ : ℝ} (hcos : 0 < Real.cos θ) (hT : T * Real.cos θ = g) :
    T * Real.sin θ = g * Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos, ← hT]
  field_simp

/-- Altitude hold within the thrust limit: for `0 < g ≤ a_max` and `|θ| ≤ arccos (g / a_max)`,
the required thrust `g / cos θ` is at most `a_max`. -/
theorem altitude_hold_thrust_le {g amax θ : ℝ} (hg : 0 < g) (hga : g ≤ amax)
    (hθ : |θ| ≤ Real.arccos (g / amax)) : g / Real.cos θ ≤ amax := by
  have ha : 0 < amax := lt_of_lt_of_le hg hga
  have hq1 : g / amax ≤ 1 := (div_le_one ha).mpr hga
  have hq0 : 0 < g / amax := div_pos hg ha
  have hcosarc : Real.cos (Real.arccos (g / amax)) = g / amax :=
    Real.cos_arccos (by linarith) hq1
  have hcosθ : g / amax ≤ Real.cos θ := by
    rw [← Real.cos_abs θ, ← hcosarc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _) hθ
  have hpos : 0 < Real.cos θ := lt_of_lt_of_le hq0 hcosθ
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ ha] at hcosθ
  nlinarith

/-- `g tan` is monotone on `[-c, c]` for `0 ≤ g`, `c < π / 2`. -/
theorem gtan_monotoneOn {g c : ℝ} (hg : 0 ≤ g) (hc : c < Real.pi / 2) :
    MonotoneOn (fun θ => g * Real.tan θ) (Set.Icc (-c) c) := by
  intro x hx y hy hxy
  have hpi := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy) hg

end TiltReach

end Formal.Physics.ThrustIntercept
