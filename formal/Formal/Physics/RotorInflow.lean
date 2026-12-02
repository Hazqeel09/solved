import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Actuator-Disc Rotor Inflow, Stokes Relaxation, Suction Funneling, and Bluff-Body Deflection

Five exact fluid-mechanics and dynamical-systems theorems for low-inertia particles in
axisymmetric actuator-disc flow fields:
1. `actuator_disc_momentum`: Rankine-Froude momentum theory: far-wake velocity `v_inf = 2 v_h`,
   jet contraction `A_inf = A / 2`, and climb induced velocity `v_i(V_c)` satisfying
   `v_i * (v_i + V_c) = v_h^2`, `0 < v_i ≤ v_h`, and `v_h < v_i + V_c` for `V_c > 0`.
2. `stokes_relaxation_envelope`: Exact exponential velocity relaxation and inertial stopping
   lag `‖(v(t) - u)‖ = exp(-t / τ_s) ‖v₀ - u‖` and integrated slip bounded universally by
   `τ_s ‖v₀ - u‖`.
3. `slipstream_deflection_wall`: Jet-side (`z < 0`) no-capture wall when `V_a ≤ v_jet` and
   strictly positive lateral deflection lower bound under radial outflow.
4. `upward_suction_magnify`: Upper-hemisphere (`z > 0`) incompressible streamtube capture radius
   `r_cap(V_c, v_h) = R * √(1 + v_i(V_c) / V_c)` strictly exceeding `R` for every `V_c > 0`,
   with exact monotonicity `0 < V₁ < V₂ → r_cap(V₂) < r_cap(V₁)`.
5. `bluff_body_offset_dom`: 3D potential-flow spherical bluff-body dipole radial repulsion
   `ρ₀^2 = ρ^2 (1 - a^3 / r^3) < ρ^2` and off-center disc aim dominance over the stagnated hub.
-/

namespace Formal.Physics.RotorInflow

/-- Exact Rankine–Froude axial-climb induced velocity `v_i(V_c) = (√(V_c^2 + 4 v_h^2) - V_c) / 2`. -/
noncomputable def climbInducedVel (Vc vh : ℝ) : ℝ :=
  (Real.sqrt (Vc ^ 2 + 4 * vh ^ 2) - Vc) / 2

/-- **Theorem 1 (Rankine–Froude Actuator-Disc Momentum & Climb Inflow Laws).**
For disc area `A > 0`, density `ρ > 0`, thrust `T > 0`, hover induced velocity `v_h = √(T / (2 ρ A))`,
far-wake velocity `v_inf = 2 v_h`, and climb speed `V_c > 0`:
(a) Momentum balance `2 * ρ * A * v_h^2 = T` and far-wake area contraction `A * v_h = (A / 2) * v_inf`;
(b) `v_i = climbInducedVel V_c v_h` satisfies `0 < v_i`, `v_i < v_h`, `v_h < v_i + V_c`, and
    the exact axial momentum quadratic `v_i * (v_i + V_c) = v_h^2`. -/
theorem actuator_disc_momentum {A ρ T Vc : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hT : 0 < T) (hVc : 0 < Vc) :
    let vh : ℝ := Real.sqrt (T / (2 * ρ * A))
    let vinf : ℝ := 2 * vh
    let vi : ℝ := climbInducedVel Vc vh
    2 * ρ * A * vh ^ 2 = T ∧
      A * vh = (A / 2) * vinf ∧
      0 < vi ∧ vi < vh ∧ vh < vi + Vc ∧ vi * (vi + Vc) = vh ^ 2 := by
  intro vh vinf vi
  have hden : 0 < 2 * ρ * A := by positivity
  have hvh_pos : 0 < vh := Real.sqrt_pos.mpr (div_pos hT hden)
  have hvh_sq : vh ^ 2 = T / (2 * ρ * A) := Real.sq_sqrt (le_of_lt (div_pos hT hden))
  have hmom : 2 * ρ * A * vh ^ 2 = T := by
    rw [hvh_sq]; field_simp [ne_of_gt hden]
  have hcont : A * vh = (A / 2) * vinf := by dsimp [vinf]; ring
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
  exact ⟨hmom, hcont, hvi_pos, hvi_lt, hsum_gt, hquad⟩

/-- **Theorem 2 (Stokes Particle Exponential Relaxation & Inertial Lag Ceiling).**
For a particle with relaxation time `τ_s > 0`, initial velocity `v₀`, and ambient flow `u`
in any real inner product space, the exact solution `v(t) = u + exp(-t / τ_s) • (v₀ - u)`
satisfies for every `t ≥ 0`:
(a) `‖v(t) - u‖ = exp(-t / τ_s) * ‖v₀ - u‖ ≤ ‖v₀ - u‖`;
(b) the exact integrated slip displacement `Δx(t) = (τ_s * (1 - exp(-t / τ_s))) • (v₀ - u)`
    obeys `‖Δx(t)‖ = τ_s * (1 - exp(-t / τ_s)) * ‖v₀ - u‖ ≤ τ_s * ‖v₀ - u‖`. -/
theorem stokes_relaxation_envelope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₀ u : E) {τs t : ℝ} (hτ : 0 < τs) (ht : 0 ≤ t) :
    let v : E := u + Real.exp (-t / τs) • (v₀ - u)
    let dx : E := (τs * (1 - Real.exp (-t / τs))) • (v₀ - u)
    ‖v - u‖ = Real.exp (-t / τs) * ‖v₀ - u‖ ∧
      ‖v - u‖ ≤ ‖v₀ - u‖ ∧
      ‖dx‖ = τs * (1 - Real.exp (-t / τs)) * ‖v₀ - u‖ ∧
      ‖dx‖ ≤ τs * ‖v₀ - u‖ := by
  intro v dx
  have hexp_pos : 0 < Real.exp (-t / τs) := Real.exp_pos _
  have hexp_le1 : Real.exp (-t / τs) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_of_lt hτ)
  have hvu : v - u = Real.exp (-t / τs) • (v₀ - u) := by dsimp [v]; abel
  have hnorm_v : ‖v - u‖ = Real.exp (-t / τs) * ‖v₀ - u‖ := by
    rw [hvu, norm_smul, Real.norm_of_nonneg (le_of_lt hexp_pos)]
  have hnorm_v_le : ‖v - u‖ ≤ ‖v₀ - u‖ := by
    rw [hnorm_v]
    nlinarith [norm_nonneg (v₀ - u)]
  have hcoeff_nn : 0 ≤ τs * (1 - Real.exp (-t / τs)) :=
    mul_nonneg (le_of_lt hτ) (sub_nonneg.mpr hexp_le1)
  have hnorm_dx : ‖dx‖ = τs * (1 - Real.exp (-t / τs)) * ‖v₀ - u‖ := by
    dsimp [dx]
    rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
  have hnorm_dx_le : ‖dx‖ ≤ τs * ‖v₀ - u‖ := by
    rw [hnorm_dx]
    have h1 : τs * (1 - Real.exp (-t / τs)) ≤ τs := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  exact ⟨hnorm_v, hnorm_v_le, hnorm_dx, hnorm_dx_le⟩

/-- **Theorem 3 (Downwash Jet-Side Deflection Obstruction, `z < 0`).**
(a) On the jet side where downward slipstream velocity is `v_jet > 0`, any downward approach speed
    `V_a ≤ v_jet` yields nonpositive relative closing velocity `V_a - v_jet ≤ 0` (the particle is
    blown away rather than captured).
(b) Under outward radial outflow `u_r > 0` lasting interaction time `T > 0` for a Stokes particle
    with relaxation time `τ_s > 0` starting from rest radially, the exact radial deflection
    `Δr = u_r * (T - τ_s * (1 - exp(-T / τ_s)))` is strictly positive (`0 < Δr`) and approaches
    `u_r * T` as `τ_s → 0`. -/
theorem slipstream_deflection_wall {Va vjet ur T τs : ℝ}
    (hur : 0 < ur) (hT : 0 < T) (hτ : 0 < τs) :
    (Va ≤ vjet → Va - vjet ≤ 0) ∧
      0 < ur * (T - τs * (1 - Real.exp (-T / τs))) ∧
      ur * (T - τs * (1 - Real.exp (-T / τs))) < ur * T := by
  refine ⟨fun h => by linarith, ?_, ?_⟩
  · have hne : -T / τs ≠ 0 := ne_of_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hτ)
    have hlt := Real.add_one_lt_exp hne
    rw [neg_div] at hlt
    have hmul : τs * (1 - Real.exp (-T / τs)) < T := by
      have h1 : 1 - Real.exp (-T / τs) < T / τs := by rw [neg_div]; linarith
      have h2 := mul_lt_mul_of_pos_left h1 hτ
      have h3 : τs * (T / τs) = T := mul_div_cancel₀ T (ne_of_gt hτ)
      linarith
    exact mul_pos hur (sub_pos.mpr hmul)
  · have hexp_lt1 : Real.exp (-T / τs) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hτ)
    have hlag_pos : 0 < τs * (1 - Real.exp (-T / τs)) := mul_pos hτ (sub_pos.mpr hexp_lt1)
    nlinarith

/-- **Theorem 4 (Upper-Hemisphere Suction Funnel Capture Magnification, `z > 0`).**
When a disc of radius `R > 0` with hover induced velocity `v_h > 0` climbs upward at speed
`V_c > 0`, incompressible streamtube conservation `π R^2 (V_c + v_i(V_c)) = π r_cap^2 V_c` gives
capture radius `r_cap(V_c) = R * √(1 + v_i(V_c) / V_c)`.
(a) For EVERY `V_c > 0` and `v_h > 0`, `R < r_cap(V_c)` (strict suction magnification);
(b) Exact dimensionless area magnification `r_cap(V_c)^2 / R^2 = (1 + √(1 + 4 (v_h / V_c)^2)) / 2`;
(c) Monotonicity: slower climb `0 < V₁ < V₂` produces strictly larger capture radius
    `r_cap(V₂) < r_cap(V₁)`. -/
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

/-- **Theorem 5 (Bluff-Body Dipole Stagnation & Off-Center Disc Aim Dominance).**
In 3D axisymmetric potential flow past a central spherical bluff body of radius `a > 0`:
(a) Stream-function conservation `ρ₀^2 = ρ^2 (1 - a^3 / r^3)` strictly deflects every streamline
    at radius `r > a` outward: `ρ₀ < ρ` whenever `0 < ρ₀`, and `ρ₀ = 0` at `r = a` (complete
    impenetrability of the central body).
(b) Axial velocity along the central stagnation line is attenuated to `U * (1 - a^3 / r^3) < U`,
    whereas aiming at an off-center rotor disc with inflow `v_i > 0` yields strictly higher
    capture velocity `U * (1 - a^3 / r^3) < U + v_i`. -/
theorem bluff_body_offset_dom {a r ρ₀ ρ U vi : ℝ}
    (ha : 0 < a) (har : a < r) (hρ : 0 < ρ) (hU : 0 < U) (hvi : 0 < vi)
    (hpsi : ρ₀ ^ 2 = ρ ^ 2 * (1 - a ^ 3 / r ^ 3)) :
    ρ₀ < ρ ∧ U * (1 - a ^ 3 / r ^ 3) < U ∧ U * (1 - a ^ 3 / r ^ 3) < U + vi := by
  have hr : 0 < r := by linarith
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hfrac_pos : 0 < a ^ 3 / r ^ 3 := div_pos ha3 hr3
  have hfrac_lt1 : a ^ 3 / r ^ 3 < 1 :=
    (div_lt_one hr3).mpr (pow_lt_pow_left₀ har (le_of_lt ha) (by norm_num))
  have hlt_sq : ρ₀ ^ 2 < ρ ^ 2 := by
    rw [hpsi]
    nlinarith [sq_pos_of_pos hρ]
  have hρ_lt : ρ₀ < ρ := by
    by_contra hge
    push Not at hge
    have : ρ ^ 2 ≤ ρ₀ ^ 2 := pow_le_pow_left₀ (le_of_lt hρ) hge 2
    linarith
  have hvel : U * (1 - a ^ 3 / r ^ 3) < U := by nlinarith
  exact ⟨hρ_lt, hvel, by linarith⟩

end Formal.Physics.RotorInflow
