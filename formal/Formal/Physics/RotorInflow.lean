import Formal.Physics.BluffDisk
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Actuator-disc inflow, streamtube capture, Stokes particle response, vortex-cylinder axis flow

Theorems for the entry `rotor-inflow-capture-barriers`.  Each is derived from stated
conservation laws or ODEs; modelling inputs appear as hypotheses and are named as such.

* `actuator_disc_derivation`: from mass, momentum and energy conservation across a uniformly
  loaded disc in axial climb, the wake velocity increment is `w = 2 v_i`, the induced velocity
  solves `v_i (v_i + V_c) = T / (2 rho A)` (hence equals `climbInducedVel`), and the wake area
  satisfies `A_w (V_c + 2 v_i) = A (V_c + v_i)` (`A_w = A / 2` in hover).
  `actuator_disc_exists` shows the system is solvable, so the hypotheses are consistent and the
  derived values are attained.
* `capture_radius_from_streamtube`, `capture_radius_from_actuator_disc`: the capture radius is
  obtained from streamtube mass conservation, not defined.
* `stokes_ode_unique`, `stokes_const_flow_solution`, `stokes_relaxation_envelope`,
  `stokes_displacement`, `stokes_ramp_lag`, `stokes_radial_deflection`: the linear Stokes-drag
  ODE `v' = (g(t) - v) / tau` is solved and its solutions are unique; bounds are read off the
  solution.
* `vortex_cylinder_axis_integral`, `vortex_cylinder_half_rule`: the axial velocity on the axis of a
  semi-infinite vortex cylinder is computed by integrating the ring Biot-Savart kernel; the disc
  value is exactly half the far-wake value, matching the momentum-theory relation `w = 2 v_i`.
* `actuator_disc_momentum`, `upward_suction_magnify`, `sphere_streamline_displacement`: closed-form
  properties (elementary), kept as supporting facts.
-/

namespace Formal.Physics.RotorInflow

open Filter Topology

/-- Closed form `v_i(V_c) = (sqrt (V_c^2 + 4 v_h^2) - V_c) / 2` of the positive root of
`v_i (v_i + V_c) = v_h^2`.  `actuator_disc_derivation` proves that the physical induced velocity
equals this expression. -/
noncomputable def climbInducedVel (Vc vh : ℝ) : ℝ :=
  (Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) - Vc) / 2

/-- A positive solution of `v_i (v_i + V_c) = v_h^2` with `V_c ≥ 0` equals `climbInducedVel`. -/
theorem climb_root_eq {Vc vh vi : ℝ} (hVc : 0 ≤ Vc) (hvi : 0 < vi)
    (hq : vi * (vi + Vc) = vh ^ 2) : vi = climbInducedVel Vc vh := by
  unfold climbInducedVel
  have h1 : Vc ^ 2 + 4 * vh ^ 2 = (2 * vi + Vc) ^ 2 := by nlinarith [hq]
  rw [h1, Real.sqrt_sq (by positivity)]
  ring

/-- **Actuator-disc momentum theory, derived from conservation laws.**
Modelling assumptions (Rankine-Froude, one-dimensional, steady, incompressible, uniform disc
loading; Leishman, *Principles of Helicopter Aerodynamics*, Ch. 2): a disc of area `A` in axial
climb at speed `Vc ≥ 0` in a fluid of density `ρ` has induced velocity `vi > 0` at the disc and
the far wake has velocity increment `w > 0` through area `Aw` (its positivity is not needed).  Hypotheses:
* mass: `ρ A (Vc + vi) = ρ Aw (Vc + w)`;
* momentum: thrust `T = ṁ w` with `ṁ = ρ A (Vc + vi)`;
* energy: `T (Vc + vi) = (1/2) ṁ ((Vc + w)^2 - Vc^2)`.
Conclusions: `w = 2 vi`, `vi (vi + Vc) = T / (2 ρ A)`, `vi = climbInducedVel Vc vh` with
`vh = sqrt (T / (2 ρ A))`, `Aw (Vc + 2 vi) = A (Vc + vi)`, and in hover `Vc = 0`:
`Aw = A / 2` and `w = 2 vh`. -/
theorem actuator_disc_derivation {ρ A T Vc vi w Aw : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (hVc : 0 ≤ Vc) (hvi : 0 < vi) (hw : 0 < w)
    (hmass : ρ * A * (Vc + vi) = ρ * Aw * (Vc + w))
    (hmom : T = ρ * A * (Vc + vi) * w)
    (henergy : T * (Vc + vi) = (1 / 2) * (ρ * A * (Vc + vi)) * ((Vc + w) ^ 2 - Vc ^ 2)) :
    w = 2 * vi ∧ vi * (vi + Vc) = T / (2 * ρ * A) ∧
      vi = climbInducedVel Vc (Real.sqrt (T / (2 * ρ * A))) ∧
      Aw * (Vc + 2 * vi) = A * (Vc + vi) ∧
      (Vc = 0 → Aw = A / 2 ∧ w = 2 * Real.sqrt (T / (2 * ρ * A))) := by
  have hM : 0 < ρ * A * (Vc + vi) * w := by positivity
  have hw2 : w = 2 * vi := by
    have key : (ρ * A * (Vc + vi) * w) * (w - 2 * vi) = 0 := by
      subst hmom
      linear_combination (-2) * henergy
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hM.ne'
    · linarith
  have hT : T = 2 * ρ * A * (vi * (vi + Vc)) := by rw [hmom, hw2]; ring
  have hq : vi * (vi + Vc) = T / (2 * ρ * A) := by
    rw [hT]; field_simp
  have hTpos : 0 < T / (2 * ρ * A) := by rw [← hq]; positivity
  have hvh2 : Real.sqrt (T / (2 * ρ * A)) ^ 2 = T / (2 * ρ * A) := Real.sq_sqrt hTpos.le
  have hroot : vi = climbInducedVel Vc (Real.sqrt (T / (2 * ρ * A))) :=
    climb_root_eq hVc hvi (by rw [hvh2]; exact hq)
  have harea : Aw * (Vc + 2 * vi) = A * (Vc + vi) := by
    have : ρ * (Aw * (Vc + w)) = ρ * (A * (Vc + vi)) := by linarith [hmass]
    have := mul_left_cancel₀ hρ.ne' this
    rw [hw2] at this
    linarith
  refine ⟨hw2, hq, hroot, harea, ?_⟩
  intro hV0
  subst hV0
  refine ⟨?_, ?_⟩
  · have : Aw * (2 * vi) = (A / 2) * (2 * vi) := by nlinarith [harea]
    exact mul_right_cancel₀ (by positivity) this
  · -- hover: vi * vi = vh^2
    have h2 : vi ^ 2 = Real.sqrt (T / (2 * ρ * A)) ^ 2 := by rw [hvh2, ← hq]; ring
    have hpos : 0 ≤ Real.sqrt (T / (2 * ρ * A)) := Real.sqrt_nonneg _
    have : vi = Real.sqrt (T / (2 * ρ * A)) := by
      nlinarith [sq_nonneg (vi - Real.sqrt (T / (2 * ρ * A))), h2]
    rw [hw2, this]

/-- **Solvability / attainment for the actuator-disc system.**  For `ρ, A, T > 0` and `Vc ≥ 0`,
with `vh = sqrt (T / (2 ρ A))`, `vi = climbInducedVel Vc vh`, `w = 2 vi` and
`Aw = A (Vc + vi) / (Vc + 2 vi)`, all of `vi > 0`, `Aw > 0` and the mass, momentum and energy
equations of `actuator_disc_derivation` hold.  Hence the conservation system has exactly this
solution (existence here, uniqueness there). -/
theorem actuator_disc_exists {ρ A T Vc : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hT : 0 < T)
    (hVc : 0 ≤ Vc) :
    let vh : ℝ := Real.sqrt (T / (2 * ρ * A))
    let vi : ℝ := climbInducedVel Vc vh
    let w : ℝ := 2 * vi
    let Aw : ℝ := A * (Vc + vi) / (Vc + 2 * vi)
    0 < vi ∧ 0 < Aw ∧
      ρ * A * (Vc + vi) = ρ * Aw * (Vc + w) ∧
      T = ρ * A * (Vc + vi) * w ∧
      T * (Vc + vi) = (1 / 2) * (ρ * A * (Vc + vi)) * ((Vc + w) ^ 2 - Vc ^ 2) := by
  intro vh vi w Aw
  have hden : 0 < 2 * ρ * A := by positivity
  have hvh : 0 < vh := Real.sqrt_pos.mpr (div_pos hT hden)
  have hvh2 : vh ^ 2 = T / (2 * ρ * A) := Real.sq_sqrt (div_pos hT hden).le
  have hsq : Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) ^ 2 = Vc ^ 2 + 4 * vh ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hgt : Vc < Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) :=
    calc Vc ≤ Real.sqrt (Vc ^ 2) := by rw [Real.sqrt_sq hVc]
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg Vc) (by nlinarith [sq_pos_of_pos hvh])
  have hvi : 0 < vi := by simp only [vi, climbInducedVel]; linarith
  have hq : vi * (vi + Vc) = vh ^ 2 := by
    simp only [vi, climbInducedVel]; nlinarith [hsq]
  have hsum : 0 < Vc + 2 * vi := by positivity
  have hAw : 0 < Aw := by positivity
  have hT' : T = 2 * ρ * A * vh ^ 2 := by rw [hvh2]; field_simp
  refine ⟨hvi, hAw, ?_, ?_, ?_⟩
  · simp only [Aw, w]
    have : Vc + 2 * vi ≠ 0 := hsum.ne'
    field_simp
  · simp only [w]
    rw [hT', ← hq]; ring
  · simp only [w]
    rw [hT', ← hq]; ring

/-- **Capture radius from streamtube mass conservation.**  Modelling assumption: incompressible
flow, the streamtube that feeds the disc has radius `rc` far upstream (speed `Vc > 0` relative to
the disc) and radius `R` at the disc (speed `Vc + vi`): `rc^2 Vc = R^2 (Vc + vi)`.  With
`vi (vi + Vc) = vh^2` (momentum theory), `rc > R` and
`rc^2 / R^2 = (1 + sqrt (1 + 4 (vh / Vc)^2)) / 2`. -/
theorem capture_radius_from_streamtube {R rc Vc vh vi : ℝ} (hR : 0 < R) (hrc : 0 < rc)
    (hVc : 0 < Vc) (hvi : 0 < vi) (hq : vi * (vi + Vc) = vh ^ 2)
    (hstream : rc ^ 2 * Vc = R ^ 2 * (Vc + vi)) :
    R < rc ∧ rc ^ 2 / R ^ 2 = (1 + Real.sqrt (1 + 4 * (vh / Vc) ^ 2)) / 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 : rc ^ 2 ≤ R ^ 2 := by nlinarith
    nlinarith [mul_pos hR hR, mul_pos hVc hvi, mul_le_mul_of_nonneg_right h1 hVc.le]
  · have hroot := climb_root_eq hVc.le hvi hq
    have hR2 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
    have h1 : rc ^ 2 / R ^ 2 = 1 + vi / Vc := by
      field_simp
      linarith [hstream]
    rw [h1, hroot]
    unfold climbInducedVel
    have hsqrt : Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) / Vc = Real.sqrt (1 + 4 * (vh / Vc) ^ 2) := by
      calc Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) / Vc
          = Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) / Real.sqrt (Vc ^ 2) := by
            rw [Real.sqrt_sq hVc.le]
        _ = Real.sqrt ((Vc ^ 2 + 4 * vh ^ 2) / Vc ^ 2) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (1 + 4 * (vh / Vc) ^ 2) := by congr 1; field_simp
    have halg : 1 + (Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) - Vc) / 2 / Vc =
        (1 + Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) / Vc) / 2 := by
      field_simp; ring
    rw [halg, hsqrt]

/-- **Capture radius from the actuator-disc conservation laws** (composition of
`actuator_disc_derivation` and `capture_radius_from_streamtube`).  With `A = π R^2`, climb speed
`Vc > 0`, the disc equations of `actuator_disc_derivation`, and the streamtube mass balance
`π rc^2 Vc = A (Vc + vi)`, the capture radius satisfies
`R < rc` and `rc^2 / R^2 = (1 + sqrt (1 + 4 (vh / Vc)^2)) / 2`, `vh = sqrt (T / (2 ρ A))`. -/
theorem capture_radius_from_actuator_disc {ρ R T Vc vi w Aw rc : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hVc : 0 < Vc) (hvi : 0 < vi) (hw : 0 < w) (hrc : 0 < rc)
    (hmass : ρ * (Real.pi * R ^ 2) * (Vc + vi) = ρ * Aw * (Vc + w))
    (hmom : T = ρ * (Real.pi * R ^ 2) * (Vc + vi) * w)
    (henergy : T * (Vc + vi) =
      (1 / 2) * (ρ * (Real.pi * R ^ 2) * (Vc + vi)) * ((Vc + w) ^ 2 - Vc ^ 2))
    (hstream : Real.pi * rc ^ 2 * Vc = (Real.pi * R ^ 2) * (Vc + vi)) :
    R < rc ∧ rc ^ 2 / R ^ 2 =
      (1 + Real.sqrt (1 + 4 * (Real.sqrt (T / (2 * ρ * (Real.pi * R ^ 2))) / Vc) ^ 2)) / 2 := by
  have hA : 0 < Real.pi * R ^ 2 := by positivity
  obtain ⟨_, hq, _, _, _⟩ := actuator_disc_derivation hρ hA hVc.le hvi hw hmass hmom henergy
  have hTpos : 0 < T / (2 * ρ * (Real.pi * R ^ 2)) := by rw [← hq]; positivity
  have hq' : vi * (vi + Vc) = Real.sqrt (T / (2 * ρ * (Real.pi * R ^ 2))) ^ 2 := by
    rw [Real.sq_sqrt hTpos.le]; exact hq
  have hs : rc ^ 2 * Vc = R ^ 2 * (Vc + vi) := by
    have := Real.pi_pos
    have h2 : Real.pi * (rc ^ 2 * Vc) = Real.pi * (R ^ 2 * (Vc + vi)) := by linarith [hstream]
    exact mul_left_cancel₀ this.ne' h2
  exact capture_radius_from_streamtube hR hrc hVc hvi hq' hs

/-- Closed-form properties of `climbInducedVel` (elementary): for `A, ρ, T, Vc > 0` and
`vh = sqrt (T / (2 ρ A))`, `2 ρ A vh^2 = T` and
`0 < vi < vh < vi + Vc`, `vi (vi + Vc) = vh^2` for `vi = climbInducedVel Vc vh`. -/
theorem actuator_disc_momentum {A ρ T Vc : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hT : 0 < T)
    (hVc : 0 < Vc) :
    let vh : ℝ := Real.sqrt (T / (2 * ρ * A))
    let vi : ℝ := climbInducedVel Vc vh
    2 * ρ * A * vh ^ 2 = T ∧
      0 < vi ∧ vi < vh ∧ vh < vi + Vc ∧ vi * (vi + Vc) = vh ^ 2 := by
  intro vh vi
  have hden : 0 < 2 * ρ * A := by positivity
  have hvh_pos : 0 < vh := Real.sqrt_pos.mpr (div_pos hT hden)
  have hvh_sq : vh ^ 2 = T / (2 * ρ * A) := Real.sq_sqrt (le_of_lt (div_pos hT hden))
  have hmom : 2 * ρ * A * vh ^ 2 = T := by
    rw [hvh_sq]; field_simp [ne_of_gt hden]
  have hrad_pos : 0 < Vc ^ 2 + 4 * vh ^ 2 := by positivity
  have hsq : Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) ^ 2 = Vc ^ 2 + 4 * vh ^ 2 :=
    Real.sq_sqrt (le_of_lt hrad_pos)
  have hgt_Vc : Vc < Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) :=
    calc Vc = Real.sqrt (Vc ^ 2) := (Real.sqrt_sq (le_of_lt hVc)).symm
      _ < Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg Vc) (by nlinarith [sq_pos_of_pos hvh_pos])
  have hvi_pos : 0 < vi := by dsimp [vi, climbInducedVel]; linarith
  have hquad : vi * (vi + Vc) = vh ^ 2 := by
    dsimp [vi, climbInducedVel]
    nlinarith [hsq]
  have hvi_lt : vi < vh := by
    by_contra hge
    push Not at hge
    have h1 : vh * (vh + Vc) ≤ vi * (vi + Vc) := by nlinarith
    have h2 : vh ^ 2 < vh * (vh + Vc) := by nlinarith
    linarith
  have hsum_gt : vh < vi + Vc := by
    by_contra hle
    push Not at hle
    have : vi * (vi + Vc) < vh ^ 2 := by nlinarith
    linarith
  exact ⟨hmom, hvi_pos, hvi_lt, hsum_gt, hquad⟩

/-- **Uniqueness for the linear Stokes ODE.**  In a real normed space `E`, any two differentiable
solutions of `v' = (g(t) - v) / τ` (any real `τ`), with the same value at `t = 0` agree everywhere.
(`d = exp (t / τ) • (v - w)` has zero derivative.) -/
theorem stokes_ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ}
    (g v w : ℝ → E)
    (hv : ∀ t, HasDerivAt v ((1 / τ) • (g t - v t)) t)
    (hw : ∀ t, HasDerivAt w ((1 / τ) • (g t - w t)) t) (h0 : v 0 = w 0) :
    ∀ t, v t = w t := by
  have hder : ∀ t, HasDerivAt (fun s : ℝ => Real.exp (s / τ) • (v s - w s)) (0 : E) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => y / τ) (1 / τ) t := (hasDerivAt_id' t).div_const τ
    have he0 := (Real.hasDerivAt_exp (t / τ)).comp t h1
    have he : HasDerivAt (fun y : ℝ => Real.exp (y / τ)) (Real.exp (t / τ) * (1 / τ)) t := he0
    have := he.smul ((hv t).sub (hw t))
    refine HasDerivAt.congr_deriv this ?_
    simp only [Pi.sub_apply]
    module
  intro t
  have hc := is_const_of_deriv_eq_zero (fun x => (hder x).differentiableAt)
    (fun x => (hder x).deriv) t 0
  simp only [zero_div, Real.exp_zero, h0, sub_self, smul_zero] at hc
  rcases smul_eq_zero.mp hc with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · exact sub_eq_zero.mp h

/-- **Closed-form solution for constant ambient flow.**  `v(t) = u + exp (-t / τ) • (v₀ - u)`
satisfies `v' = (u - v) / τ` and `v(0) = v₀`. -/
theorem stokes_const_flow_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v₀ : E) {τ : ℝ} (hτ : 0 < τ) :
    (∀ t, HasDerivAt (fun s : ℝ => u + Real.exp (-s / τ) • (v₀ - u))
      ((1 / τ) • (u - (u + Real.exp (-t / τ) • (v₀ - u)))) t) ∧
    u + Real.exp (-(0 : ℝ) / τ) • (v₀ - u) = v₀ := by
  refine ⟨fun t => ?_, by simp⟩
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
    have := ((hasDerivAt_id' t).neg).div_const τ
    simpa using this
  have h2 := (Real.hasDerivAt_exp (-t / τ)).comp t h1
  have h3 := (h2.smul_const (v₀ - u)).const_add u
  refine HasDerivAt.congr_deriv h3 ?_
  have hτ' : τ ≠ 0 := hτ.ne'
  module

/-- **Relaxation of a Stokes particle in constant flow (derived).**  If `v` is any differentiable
solution of `v' = (u - v) / τ` (`τ > 0`) in a real normed space, then for all `t ≥ 0`
`v t = u + exp (-t / τ) • (v 0 - u)`, `‖v t - u‖ = exp (-t / τ) ‖v 0 - u‖ ≤ ‖v 0 - u‖`. -/
theorem stokes_relaxation_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) (u : E) (v : ℝ → E)
    (hv : ∀ t, HasDerivAt v ((1 / τ) • (u - v t)) t) {t : ℝ} (ht : 0 ≤ t) :
    v t = u + Real.exp (-t / τ) • (v 0 - u) ∧
      ‖v t - u‖ = Real.exp (-t / τ) * ‖v 0 - u‖ ∧ ‖v t - u‖ ≤ ‖v 0 - u‖ := by
  obtain ⟨hsol, h0⟩ := stokes_const_flow_solution u (v 0) hτ
  have heq := stokes_ode_unique (fun _ => u) v _ hv hsol (by rw [h0])
  have hform : v t = u + Real.exp (-t / τ) • (v 0 - u) := heq t
  have hexp_pos : 0 < Real.exp (-t / τ) := Real.exp_pos _
  have hexp_le1 : Real.exp (-t / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hτ.le
  have hn : ‖v t - u‖ = Real.exp (-t / τ) * ‖v 0 - u‖ := by
    rw [hform, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hexp_pos.le]
  refine ⟨hform, hn, ?_⟩
  rw [hn]
  nlinarith [norm_nonneg (v 0 - u)]

/-- **Slip displacement of a Stokes particle in constant flow (derived).**  If `v` solves
`v' = (u - v) / τ` and `x' = v`, then for every `t`,
`x t = x 0 + t • u + (τ (1 - exp (-t / τ))) • (v 0 - u)`; in particular, for `t ≥ 0`,
`‖x t - x 0 - t • u‖ = τ (1 - exp (-t/τ)) ‖v 0 - u‖ ≤ τ ‖v 0 - u‖`. -/
theorem stokes_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) (u : E) (x v : ℝ → E)
    (hv : ∀ t, HasDerivAt v ((1 / τ) • (u - v t)) t) (hx : ∀ t, HasDerivAt x (v t) t) :
    (∀ t, x t = x 0 + t • u + (τ * (1 - Real.exp (-t / τ))) • (v 0 - u)) ∧
      ∀ t, 0 ≤ t → ‖x t - x 0 - t • u‖ = τ * (1 - Real.exp (-t / τ)) * ‖v 0 - u‖ ∧
        ‖x t - x 0 - t • u‖ ≤ τ * ‖v 0 - u‖ := by
  have hform : ∀ t, v t = u + Real.exp (-t / τ) • (v 0 - u) := by
    intro t
    obtain ⟨hsol, h0⟩ := stokes_const_flow_solution u (v 0) hτ
    exact stokes_ode_unique (fun _ => u) v _ hv hsol (by rw [h0]) t
  have hc : ∀ t, HasDerivAt (fun s : ℝ => τ * (1 - Real.exp (-s / τ))) (Real.exp (-t / τ)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
      have := ((hasDerivAt_id' t).neg).div_const τ
      simpa using this
    have h2 := (Real.hasDerivAt_exp (-t / τ)).comp t h1
    have := (h2.const_sub 1).const_mul τ
    refine HasDerivAt.congr_deriv this ?_
    have hτ' : τ ≠ 0 := hτ.ne'
    field_simp
  have hder : ∀ t, HasDerivAt
      (fun s : ℝ => x s - s • u - (τ * (1 - Real.exp (-s / τ))) • (v 0 - u)) (0 : E) t := by
    intro t
    have h1 := (hx t).sub ((hasDerivAt_id' t).smul_const u)
    have h2 := h1.sub ((hc t).smul_const (v 0 - u))
    refine HasDerivAt.congr_deriv h2 ?_
    rw [hform t]
    simp only [one_smul]
    abel
  have hall : ∀ t, x t = x 0 + t • u + (τ * (1 - Real.exp (-t / τ))) • (v 0 - u) := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0
    simp only [zero_smul, neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero,
      sub_zero] at this
    rw [sub_sub, sub_eq_iff_eq_add] at this
    rw [this]; abel
  refine ⟨hall, fun t ht => ?_⟩
  have hexp_le1 : Real.exp (-t / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hτ.le
  have hcoeff : 0 ≤ τ * (1 - Real.exp (-t / τ)) := mul_nonneg hτ.le (sub_nonneg.mpr hexp_le1)
  have hn : ‖x t - x 0 - t • u‖ = τ * (1 - Real.exp (-t / τ)) * ‖v 0 - u‖ := by
    have : x t - x 0 - t • u = (τ * (1 - Real.exp (-t / τ))) • (v 0 - u) := by
      rw [hall t]; abel
    rw [this, norm_smul, Real.norm_of_nonneg hcoeff]
  refine ⟨hn, ?_⟩
  rw [hn]
  have h1 : τ * (1 - Real.exp (-t / τ)) ≤ τ := by
    nlinarith [Real.exp_pos (-t / τ)]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **Stokes particle in a linearly ramped flow (derived).**  Scalar velocities.  If
`v' = (u0 + a t - v) / τ` (`τ > 0`), then for every `t`
`v t - (u0 + a t) = -(a τ) + exp (-t / τ) (v 0 - u0 + a τ)`.
If the particle starts at flow speed (`v 0 = u0`) and `a ≥ 0`, the slip equals
`-(a τ (1 - exp (-t/τ)))`, satisfies `|slip| ≤ a τ` for `t ≥ 0`, and tends to `-(a τ)` as
`t → ∞` (steady lag `a τ`, approached but not attained at finite `t` when `a > 0`). -/
theorem stokes_ramp_lag {τ u0 a : ℝ} (hτ : 0 < τ) (v : ℝ → ℝ)
    (hv : ∀ t, HasDerivAt v ((1 / τ) * (u0 + a * t - v t)) t) :
    (∀ t, v t - (u0 + a * t) = -(a * τ) + Real.exp (-t / τ) * (v 0 - u0 + a * τ)) ∧
    (v 0 = u0 → 0 ≤ a →
      (∀ t, v t - (u0 + a * t) = -(a * τ * (1 - Real.exp (-t / τ)))) ∧
      (∀ t, 0 ≤ t → |v t - (u0 + a * t)| ≤ a * τ) ∧
      Tendsto (fun t => v t - (u0 + a * t)) atTop (𝓝 (-(a * τ)))) := by
  have hp : ∀ t, HasDerivAt
      (fun s : ℝ => u0 + a * s - a * τ + Real.exp (-s / τ) * (v 0 - u0 + a * τ))
      ((1 / τ) * (u0 + a * t - (u0 + a * t - a * τ +
        Real.exp (-t / τ) * (v 0 - u0 + a * τ)))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
      have := ((hasDerivAt_id' t).neg).div_const τ
      simpa using this
    have h2 := (Real.hasDerivAt_exp (-t / τ)).comp t h1
    have h3 := (((hasDerivAt_id' t).const_mul a).const_add u0).sub_const (a * τ)
    have h4 := h3.add (h2.mul_const (v 0 - u0 + a * τ))
    refine HasDerivAt.congr_deriv h4 ?_
    have hτ' : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  have hsol := stokes_ode_unique (E := ℝ) (fun t => u0 + a * t) v
    (fun s => u0 + a * s - a * τ + Real.exp (-s / τ) * (v 0 - u0 + a * τ))
    (fun t => by simpa [smul_eq_mul] using hv t)
    (fun t => by simpa [smul_eq_mul] using hp t) (by simp)
  have hform : ∀ t, v t - (u0 + a * t) = -(a * τ) + Real.exp (-t / τ) * (v 0 - u0 + a * τ) := by
    intro t
    have := hsol t
    rw [this]; ring
  refine ⟨hform, fun h0 ha => ?_⟩
  have hform' : ∀ t, v t - (u0 + a * t) = -(a * τ * (1 - Real.exp (-t / τ))) := by
    intro t
    rw [hform t, h0]; ring
  refine ⟨hform', fun t ht => ?_, ?_⟩
  · rw [hform', abs_neg]
    have hexp_le1 : Real.exp (-t / τ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hτ.le
    have hexp_pos : 0 < Real.exp (-t / τ) := Real.exp_pos _
    have haτ := mul_nonneg ha hτ.le
    rw [abs_of_nonneg (mul_nonneg haτ (by linarith))]
    nlinarith [haτ, hexp_pos]
  · have hlim : Tendsto (fun t : ℝ => Real.exp (-t / τ)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t / τ) atTop atTop :=
        Tendsto.atTop_div_const hτ tendsto_id
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr (fun t => ?_)
      simp only [Function.comp]
      congr 1; ring
    have h := ((tendsto_const_nhds (x := a * τ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim)).neg
    simp only [sub_zero, mul_one] at h
    exact h.congr (fun t => (hform' t).symm)

/-- **Radial deflection of a Stokes particle under constant outflow (derived).**  If a particle
starts at rest radially (`v 0 = 0`, `x 0 = 0`) in a constant radial outflow `ur > 0`, with
`v' = (ur - v) / τ`, `x' = v`, then for every `T > 0`
`x T = ur (T - τ (1 - exp (-T / τ)))` and `0 < x T < ur T`. -/
theorem stokes_radial_deflection {τ ur : ℝ} (hτ : 0 < τ) (hur : 0 < ur) (x v : ℝ → ℝ)
    (hv : ∀ t, HasDerivAt v ((1 / τ) * (ur - v t)) t) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv0 : v 0 = 0) (hx0 : x 0 = 0) {T : ℝ} (hT : 0 < T) :
    x T = ur * (T - τ * (1 - Real.exp (-T / τ))) ∧ 0 < x T ∧ x T < ur * T := by
  have hd := (stokes_displacement (E := ℝ) hτ ur x v
    (fun t => by simpa [smul_eq_mul] using hv t) hx).1 T
  simp only [smul_eq_mul, hv0, hx0] at hd
  have hform : x T = ur * (T - τ * (1 - Real.exp (-T / τ))) := by rw [hd]; ring
  have hexp_lt1 : Real.exp (-T / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hτ)
  have hlag_pos : 0 < τ * (1 - Real.exp (-T / τ)) := mul_pos hτ (sub_pos.mpr hexp_lt1)
  have hne : -T / τ ≠ 0 := ne_of_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hτ)
  have hlt := Real.add_one_lt_exp hne
  have hmul : τ * (1 - Real.exp (-T / τ)) < T := by
    have h1 : 1 - Real.exp (-T / τ) < T / τ := by rw [neg_div] at hlt; rw [neg_div]; linarith
    have h2 := mul_lt_mul_of_pos_left h1 hτ
    have h3 : τ * (T / τ) = T := mul_div_cancel₀ T hτ.ne'
    linarith
  refine ⟨hform, ?_, ?_⟩
  · rw [hform]; exact mul_pos hur (sub_pos.mpr hmul)
  · rw [hform]; nlinarith

/-- Closed-form properties of the capture radius expression `R sqrt (1 + vi(Vc) / Vc)`
(elementary): for `R, vh, Vc > 0`: `R < rcap Vc`, `rcap^2/R^2 = (1 + sqrt (1 + 4 (vh/Vc)^2))/2`,
and `rcap V₂ < rcap V₁` for `0 < V₁ < V₂`.  That this expression is the capture radius is
`capture_radius_from_streamtube`. -/
theorem upward_suction_magnify {R vh Vc V₁ V₂ : ℝ} (hR : 0 < R) (hvh : 0 < vh) (hVc : 0 < Vc)
    (hV₁ : 0 < V₁) (hV12 : V₁ < V₂) :
    let rcap : ℝ → ℝ := fun V => R * Real.sqrt (1 + climbInducedVel V vh / V)
    R < rcap Vc ∧
      (rcap Vc) ^ 2 / R ^ 2 = (1 + Real.sqrt (1 + 4 * (vh / Vc) ^ 2)) / 2 ∧
      rcap V₂ < rcap V₁ := by
  intro rcap
  have hvi_pos : ∀ V : ℝ, 0 < V → 0 < climbInducedVel V vh := fun V hV => by
    dsimp [climbInducedVel]
    have hgt : V < Real.sqrt (V ^ 2 + 4 * vh ^ 2) :=
      calc V = Real.sqrt (V ^ 2) := (Real.sqrt_sq (le_of_lt hV)).symm
        _ < Real.sqrt (V ^ 2 + 4 * vh ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg V) (by nlinarith [sq_pos_of_pos hvh])
    linarith
  have hratio_id : ∀ V : ℝ, 0 < V →
      1 + climbInducedVel V vh / V = (1 + Real.sqrt (1 + 4 * (vh / V) ^ 2)) / 2 := fun V hV => by
    dsimp [climbInducedVel]
    have hsqrt : Real.sqrt (V ^ 2 + 4 * vh ^ 2) / V = Real.sqrt (1 + 4 * (vh / V) ^ 2) := by
      calc Real.sqrt (V ^ 2 + 4 * vh ^ 2) / V
          = Real.sqrt (V ^ 2 + 4 * vh ^ 2) / Real.sqrt (V ^ 2) := by rw [Real.sqrt_sq (le_of_lt hV)]
        _ = Real.sqrt ((V ^ 2 + 4 * vh ^ 2) / V ^ 2) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (1 + 4 * (vh / V) ^ 2) := by congr 1; field_simp [ne_of_gt hV]
    have halg : 1 + (Real.sqrt (V ^ 2 + 4 * vh ^ 2) - V) / 2 / V =
        (1 + Real.sqrt (V ^ 2 + 4 * vh ^ 2) / V) / 2 := by
      field_simp [ne_of_gt hV]; ring
    rw [halg, hsqrt]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [rcap]
    have hgt1 : 1 < 1 + climbInducedVel Vc vh / Vc := by
      linarith [div_pos (hvi_pos Vc hVc) hVc]
    have hsq : 1 < Real.sqrt (1 + climbInducedVel Vc vh / Vc) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + climbInducedVel Vc vh / Vc) := Real.sqrt_lt_sqrt (by norm_num) hgt1
    nlinarith
  · dsimp [rcap]
    have hnn : 0 ≤ 1 + climbInducedVel Vc vh / Vc := by
      linarith [div_pos (hvi_pos Vc hVc) hVc]
    rw [mul_pow, Real.sq_sqrt hnn]
    have hR2 : R ^ 2 ≠ 0 := ne_of_gt (pow_pos hR 2)
    rw [mul_div_cancel_left₀ _ hR2, hratio_id Vc hVc]
  · dsimp [rcap]
    have hV₂ : 0 < V₂ := by linarith
    rw [hratio_id V₁ hV₁, hratio_id V₂ hV₂]
    apply mul_lt_mul_of_pos_left _ hR
    apply Real.sqrt_lt_sqrt (by positivity)
    have hdiv : vh / V₂ < vh / V₁ := div_lt_div_of_pos_left hvh hV₁ hV12
    have hsq : (vh / V₂) ^ 2 < (vh / V₁) ^ 2 :=
      pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
    have hrt : Real.sqrt (1 + 4 * (vh / V₂) ^ 2) < Real.sqrt (1 + 4 * (vh / V₁) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith

/-- **Axial velocity on the axis of a semi-infinite vortex cylinder (derived integral).**
Modelling assumption: the wake is a vortex cylinder of radius `R`, strength `γ` per unit length,
extending over `ζ ∈ (0, ∞)` downstream of the disc plane; a ring of circulation `γ dζ` induces on
the axis, at axial distance `s = z - ζ` from the ring, the Biot-Savart velocity
`(γ dζ / 2) R^2 / (R^2 + s^2)^(3/2)`.  The ring integral over the wake is
`∫_{ζ>0} R^2 / sqrt(R^2 + (ζ - z)^2)^3 dζ = 1 + z / sqrt (R^2 + z^2)`
(`z` measured downstream from the disc plane), so the axial velocity is
`(γ/2) (1 + z / sqrt (R^2 + z^2))`. -/
theorem vortex_cylinder_axis_integral {R z : ℝ} (hR : 0 < R) :
    ∫ ζ in Set.Ioi (0 : ℝ), R ^ 2 / Real.sqrt (R ^ 2 + (ζ - z) ^ 2) ^ 3 =
      1 + z / Real.sqrt (R ^ 2 + z ^ 2) := by
  have hd : ∀ ζ ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => (y - z) / Real.sqrt (R ^ 2 + (y - z) ^ 2))
        (R ^ 2 / Real.sqrt (R ^ 2 + (ζ - z) ^ 2) ^ 3) ζ := fun ζ _ =>
    (Formal.Physics.BluffDisk.hasDerivAt_axisRatio hR (ζ - z)).comp_sub_const ζ z
  have hlim : Tendsto (fun y : ℝ => (y - z) / Real.sqrt (R ^ 2 + (y - z) ^ 2)) atTop (𝓝 1) :=
    (Formal.Physics.BluffDisk.tendsto_axisRatio hR).comp (tendsto_atTop_add_const_right _ (-z)
      tendsto_id |>.congr (fun y => by simp [sub_eq_add_neg]))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => by positivity) hlim]
  simp only [zero_sub, neg_sq, neg_div]
  ring

/-- **Half rule for the vortex cylinder, matching momentum theory.**  For wake strength `γ = 2 vi`
(the far-wake velocity increment `w = 2 vi` of `actuator_disc_derivation`), the on-axis velocity
`W z = (γ/2) (1 + z / sqrt (R^2 + z^2))` of `vortex_cylinder_axis_integral` satisfies
`W 0 = vi` (disc value is half the far-wake value), `W z → 2 vi` as `z → +∞`, and on the
upstream axis at distance `h`, `W (-h) = vi * diskDecay R h` for every `h`. -/
theorem vortex_cylinder_half_rule {R γ vi h : ℝ} (hR : 0 < R) (hγ : γ = 2 * vi) :
    let W : ℝ → ℝ := fun z => (γ / 2) * (1 + z / Real.sqrt (R ^ 2 + z ^ 2))
    (∀ z, W z = (γ / 2) * ∫ ζ in Set.Ioi (0 : ℝ), R ^ 2 / Real.sqrt (R ^ 2 + (ζ - z) ^ 2) ^ 3) ∧
    W 0 = vi ∧ Tendsto W atTop (𝓝 (2 * vi)) ∧
    W (-h) = vi * Formal.Physics.BluffDisk.diskDecay R h := by
  intro W
  refine ⟨fun z => by simp only [W, vortex_cylinder_axis_integral hR], ?_, ?_, ?_⟩
  · simp [W, hγ]
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Formal.Physics.BluffDisk.tendsto_axisRatio hR)).const_mul (γ / 2)
    have e : γ / 2 * (1 + 1) = 2 * vi := by rw [hγ]; ring
    rw [e] at h
    exact h
  · simp only [W, Formal.Physics.BluffDisk.diskDecay, hγ, neg_sq, neg_div]
    ring

/-- **Streamline displacement past a sphere (elementary, with modelling input).**
Modelling assumption: potential flow past a sphere of radius `a`, Stokes stream function
`ψ = (1/2) U ρ^2 (1 - a^3 / r^3)` (`ρ` cylindrical radius, `r` spherical radius, `U > 0` the
free-stream speed) is constant along streamlines; a streamline with upstream radius `ρ₀` has
`ψ = (1/2) U ρ₀^2`.  Then at `r > a`, `ρ₀ < ρ`, and the axial speed `U (1 - a^3 / r^3)` on the
stagnation line is below `U`. -/
theorem sphere_streamline_displacement {a r ρ₀ ρ U : ℝ}
    (ha : 0 < a) (har : a < r) (hρ : 0 < ρ) (hU : 0 < U)
    (hpsi : (1 / 2) * U * ρ₀ ^ 2 = (1 / 2) * U * ρ ^ 2 * (1 - a ^ 3 / r ^ 3)) :
    ρ₀ < ρ ∧ U * (1 - a ^ 3 / r ^ 3) < U := by
  have hr : 0 < r := by linarith
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hfrac_pos : 0 < a ^ 3 / r ^ 3 := div_pos ha3 hr3
  have hfrac_lt1 : a ^ 3 / r ^ 3 < 1 :=
    (div_lt_one hr3).mpr (pow_lt_pow_left₀ har (le_of_lt ha) (by norm_num))
  have hρ0 : ρ₀ ^ 2 = ρ ^ 2 * (1 - a ^ 3 / r ^ 3) := by
    have : (1 / 2 * U) * ρ₀ ^ 2 = (1 / 2 * U) * (ρ ^ 2 * (1 - a ^ 3 / r ^ 3)) := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hlt_sq : ρ₀ ^ 2 < ρ ^ 2 := by
    rw [hρ0]
    nlinarith [sq_pos_of_pos hρ]
  have hρ_lt : ρ₀ < ρ := by
    by_contra hge
    push Not at hge
    have : ρ ^ 2 ≤ ρ₀ ^ 2 := pow_le_pow_left₀ (le_of_lt hρ) hge 2
    linarith
  have hvel : U * (1 - a ^ 3 / r ^ 3) < U := by nlinarith
  exact ⟨hρ_lt, hvel⟩

end Formal.Physics.RotorInflow
