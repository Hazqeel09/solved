import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Quadratic-drag fall, source-disc axial inflow, and drag-regime crossover

This module derives, rather than defines, the closed forms that the entry
`bluff-drag-finite-disk-inflow` uses.

1. `quadratic_drag_fall`: the explicit solution `v(t) = v_t (1 - q) / (1 + q)`,
   `q = exp(-2 g t / v_t)`, of the fall ODE `v' = g - (rho Cd A / (2 m)) v^2`, `v(0) = 0`
   (modelling input: Newton drag `1/2 rho Cd A v^2`).  It increases strictly, stays below
   `v_t = sqrt(2 m g / (rho Cd A))`, tends to `v_t`, and `v_t` is the unique positive
   equilibrium.
2. `source_disc_axis_integral`: integrating the point-source kernel over a disc of radius `R`
   gives, on the axis at height `z > 0`, exactly `1 - z / sqrt(R^2 + z^2) = diskDecay R z`.
   The decay profile is therefore a computed integral, not a definition.
3. `finite_disk_decay`, `finite_disk_envelope`: monotonicity and a two-sided algebraic sandwich of
   that profile.
4. `stokes_newton_force_crossover`: the Stokes and Newton drag forces cross at `Re = 24 / Cd`.
5. `duct_tilt_aperture`: elementary cosine monotonicity.
-/

namespace Formal.Physics.BluffDisk

open Filter Topology

/-- Axial profile `f(R, z) = 1 - z / sqrt(R^2 + z^2)`.  `source_disc_axis_integral` shows it is
the on-axis integral of the point-source kernel over a disc of radius `R`. -/
noncomputable def diskDecay (R z : ℝ) : ℝ :=
  1 - z / Real.sqrt (R ^ 2 + z ^ 2)

/-- Derivative of `x ↦ x / sqrt(c^2 + x^2)` is `c^2 / sqrt(c^2 + x^2)^3`. -/
theorem hasDerivAt_axisRatio {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / Real.sqrt (c ^ 2 + y ^ 2))
      (c ^ 2 / Real.sqrt (c ^ 2 + x ^ 2) ^ 3) x := by
  have hpos : 0 < c ^ 2 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (c ^ 2 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (c ^ 2 + x ^ 2) ^ 2 = c ^ 2 + x ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun y : ℝ => c ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (c ^ 2)
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_id x).div h2 hs.ne'
  refine HasDerivAt.congr_deriv (show HasDerivAt (fun y : ℝ => y / Real.sqrt (c ^ 2 + y ^ 2)) _ x from h3) ?_
  simp only [id]
  generalize Real.sqrt (c ^ 2 + x ^ 2) = s at hs hsq
  field_simp
  nlinarith [hsq]

/-- The ratio `x / sqrt(c^2 + x^2)` tends to `1` at `+∞` (squeezed by `1 - c^2 / (2 x^2)`). -/
theorem tendsto_axisRatio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x / Real.sqrt (c ^ 2 + x ^ 2)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun x : ℝ => 1 - c ^ 2 / (2 * x ^ 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => c ^ 2 / (2 * x ^ 2)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    -- `1 - c^2/(2x^2) ≤ x / s` via `1 - x/s = c^2/(s(s+x)) ≤ c^2/(2x^2)`
    have hs : 0 < Real.sqrt (c ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (c ^ 2 + x ^ 2) ^ 2 = c ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hxs : x < Real.sqrt (c ^ 2 + x ^ 2) := by
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
        _ < _ := Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith [sq_pos_of_pos hc])
    generalize Real.sqrt (c ^ 2 + x ^ 2) = s at hs hsq hxs
    have h2 : 1 - x / s = c ^ 2 / (s * (s + x)) := by
      field_simp; nlinarith [hsq]
    have h3 : c ^ 2 / (s * (s + x)) ≤ c ^ 2 / (2 * x ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    linarith [h2, h3]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs : 0 < Real.sqrt (c ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hxs : x < Real.sqrt (c ^ 2 + x ^ 2) := by
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
        _ < _ := Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith [sq_pos_of_pos hc])
    exact ((div_lt_one hs).mpr hxs).le

/-- **Quadratic-drag fall (derived).**  Modelling input: a body of mass `m` falls under gravity `g`
and Newton drag `1/2 rho Cd A v^2`, i.e. `v' = g - (rho Cd A / (2 m)) v^2`.  With
`v_t = sqrt (2 m g / (rho Cd A))` and `q(t) = exp (-2 g t / v_t)`, the function
`v(t) = v_t (1 - q) / (1 + q)` solves this ODE with `v 0 = 0`; it is strictly increasing,
satisfies `|v t| < v_t`, tends to `v_t`, and `v_t` is the only positive equilibrium
(drag = weight).  (Uniqueness of the initial-value solution is not formalized.) -/
theorem quadratic_drag_fall {m g ρ Cd A : ℝ} (hm : 0 < m) (hg : 0 < g) (hρ : 0 < ρ)
    (hCd : 0 < Cd) (hA : 0 < A) :
    let vt : ℝ := Real.sqrt (2 * m * g / (ρ * Cd * A))
    let v : ℝ → ℝ := fun t =>
      vt * ((1 - Real.exp (-(2 * g / vt) * t)) / (1 + Real.exp (-(2 * g / vt) * t)))
    0 < vt ∧
    (∀ t, HasDerivAt v (g - ρ * Cd * A / (2 * m) * v t ^ 2) t) ∧
    v 0 = 0 ∧
    (∀ t, |v t| < vt) ∧
    StrictMono v ∧
    Tendsto v atTop (𝓝 vt) ∧
    (∀ w : ℝ, 0 < w → g - ρ * Cd * A / (2 * m) * w ^ 2 = 0 → w = vt) := by
  intro vt v
  have hden : 0 < ρ * Cd * A := by positivity
  have hq0 : 0 < 2 * m * g / (ρ * Cd * A) := by positivity
  have hvt : 0 < vt := Real.sqrt_pos.mpr hq0
  have hvt2 : vt ^ 2 = 2 * m * g / (ρ * Cd * A) := Real.sq_sqrt hq0.le
  set k : ℝ := ρ * Cd * A / (2 * m) with hk
  have hkpos : 0 < k := by positivity
  have hkv : k * vt ^ 2 = g := by
    rw [hvt2, hk]; field_simp
  have hderiv : ∀ t, HasDerivAt v (g - k * v t ^ 2) t := by
    intro t
    have hc : 0 < 2 * g / vt := by positivity
    have h1 : HasDerivAt (fun y : ℝ => -(2 * g / vt) * y) (-(2 * g / vt) * 1) t :=
      (hasDerivAt_id' t).const_mul (-(2 * g / vt))
    have h2 := (Real.hasDerivAt_exp (-(2 * g / vt) * t)).comp t h1
    have hqpos : 0 < Real.exp (-(2 * g / vt) * t) := Real.exp_pos _
    have h3 := (h2.const_sub 1).div (h2.const_add 1) (by positivity)
    have h4 := h3.const_mul vt
    refine HasDerivAt.congr_deriv (show HasDerivAt v _ t from h4) ?_
    simp only [v, Function.comp]
    generalize Real.exp (-(2 * g / vt) * t) = q at hqpos
    have e : k * (vt * ((1 - q) / (1 + q))) ^ 2 = (k * vt ^ 2) * ((1 - q) / (1 + q)) ^ 2 := by ring
    rw [e, hkv]
    have : (1 + q) ≠ 0 := by positivity
    field_simp
    ring
  have hbound : ∀ t, |v t| < vt := by
    intro t
    have hqpos : 0 < Real.exp (-(2 * g / vt) * t) := Real.exp_pos _
    set q := Real.exp (-(2 * g / vt) * t)
    have hr : |(1 - q) / (1 + q)| < 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + q), div_lt_one (by positivity),
        abs_lt]
      constructor <;> linarith
    simp only [v]
    rw [abs_mul, abs_of_pos hvt]
    nlinarith
  refine ⟨hvt, hderiv, ?_, hbound, ?_, ?_, ?_⟩
  · simp [v]
  · apply strictMono_of_deriv_pos
    intro t
    rw [(hderiv t).deriv]
    have h := hbound t
    have : v t ^ 2 < vt ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_lt.mp h |>.1]) (abs_lt.mp h |>.2)
      exact this
    nlinarith
  · have hc : 0 < 2 * g / vt := by positivity
    have hq : Tendsto (fun t : ℝ => Real.exp (-(2 * g / vt) * t)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => 2 * g / vt * t) atTop atTop :=
        Tendsto.const_mul_atTop hc tendsto_id
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr (fun t => ?_)
      simp only [Function.comp]
      congr 1; ring
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hq) (by norm_num)
    simpa [v] using this.const_mul vt
  · intro w hw h0
    have : k * (w ^ 2 - vt ^ 2) = 0 := by linarith
    have h2 : w ^ 2 - vt ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hkpos.ne'
      · exact h
    nlinarith [sq_nonneg (w - vt), mul_pos hw hvt]

/-- **Source-disc axial integral (derived).**  A point source of unit strength `4π` at radial
distance `r` in the disc plane induces on the axis at height `z` the axial velocity
`z / (r^2 + z^2)^(3/2)`; an annulus has area element `2π r dr` and strength density `1/(2π)`.
Integrating over the disc, for `z > 0`:
`∫₀^R r z / sqrt(r^2 + z^2)^3 dr = 1 - z / sqrt(R^2 + z^2) = diskDecay R z` (the identity holds for every real `R`; no sign condition is needed). -/
theorem source_disc_axis_integral {R z : ℝ} (hz : 0 < z) :
    ∫ r in (0 : ℝ)..R, r * z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 = diskDecay R z := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun y : ℝ => -(z / Real.sqrt (y ^ 2 + z ^ 2)))
        (r * z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3) r := by
    intro r _
    have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
    have hs : 0 < Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (r ^ 2 + z ^ 2) ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + z ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (z ^ 2)
    have h2 := h1.sqrt hpos.ne'
    have h3 := ((hasDerivAt_const r z).div h2 hs.ne').neg
    refine HasDerivAt.congr_deriv (show HasDerivAt (fun y : ℝ => -(z / Real.sqrt (y ^ 2 + z ^ 2))) _ r from h3) ?_
    generalize Real.sqrt (r ^ 2 + z ^ 2) = s at hs hsq
    field_simp
    ring
  have hcont : Continuous fun r : ℝ => r * z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r
    have : 0 < r ^ 2 + z ^ 2 := by positivity
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h0 : Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2) = z := by
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hz.le]
  simp only [diskDecay, h0]
  rw [div_self hz.ne']
  ring

/-- Theorem 2 (properties of the derived profile):
For disk radius `R > 0` and axial heights `0 ≤ z₁ < z₂`, `0 < f(R, z₁) ≤ 1`, `f(R, 0) = 1`, and
`f(R, z₂) < f(R, z₁)`. -/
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
      have hsq : (z1 / Real.sqrt (R ^ 2 + z1 ^ 2)) ^ 2 <
          (z2 / Real.sqrt (R ^ 2 + z2 ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hzsq : z1 ^ 2 < z2 ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      have hnn1 : 0 ≤ z1 / Real.sqrt (R ^ 2 + z1 ^ 2) := div_nonneg hz1 (le_of_lt hs1)
      have hnn2 : 0 ≤ z2 / Real.sqrt (R ^ 2 + z2 ^ 2) :=
        div_nonneg (le_of_lt hz2) (le_of_lt hs2)
      nlinarith
    linarith
  exact ⟨⟨hpos, hle1⟩, hzero, hdec⟩

/-- Theorem 3 (two-sided algebraic envelope of the derived profile):
for `R, z > 0`, `R^2 / (2 (R^2 + z^2)) < diskDecay R z < R^2 / (2 z^2)`. -/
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

/-- Newtonian terminal velocity closed form (algebraic companion of `quadratic_drag_fall`):
for `m, g, rho, Cd, A > 0`, `v_t = sqrt (2 m g / (rho Cd A)) > 0` satisfies
`(1/2) rho Cd A v_t^2 = m g` and is strictly smaller for a larger `Cd`. -/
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

/-- **Stokes-versus-Newton drag crossover (from the force laws).**  Modelling inputs: Stokes drag
`F_S = 3 π μ d v` and Newton drag `F_N = (1/2) ρ Cd (π d^2 / 4) v^2` on a sphere of diameter `d`
at speed `v > 0`, with `Re = ρ v d / μ`.  Then `F_N > F_S ↔ Re > 24 / Cd`, `F_N = F_S ↔ Re = 24/Cd`,
`F_N < F_S ↔ Re < 24 / Cd`. -/
theorem stokes_newton_force_crossover {μ ρ d v Cd : ℝ} (hμ : 0 < μ) (hd : 0 < d)
    (hv : 0 < v) (hCd : 0 < Cd) :
    let Re : ℝ := ρ * v * d / μ
    let FS : ℝ := 3 * Real.pi * μ * d * v
    let FN : ℝ := (1 / 2) * ρ * Cd * (Real.pi * d ^ 2 / 4) * v ^ 2
    (FS < FN ↔ 24 / Cd < Re) ∧ (FN = FS ↔ Re = 24 / Cd) ∧ (FN < FS ↔ Re < 24 / Cd) := by
  intro Re FS FN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkey : FN - FS = (Real.pi * d * v * μ * Cd / 8) * (Re - 24 / Cd) := by
    simp only [FN, FS, Re]
    field_simp
    ring
  have hc : 0 < Real.pi * d * v * μ * Cd / 8 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; nlinarith [hkey, hc]
    · intro h; nlinarith [hkey, hc]
  · constructor
    · intro h
      have : (Real.pi * d * v * μ * Cd / 8) * (Re - 24 / Cd) = 0 := by rw [← hkey, h]; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hc.ne'
      · linarith
    · intro h
      have : FN - FS = 0 := by rw [hkey, h]; ring
      linarith
  · constructor
    · intro h; nlinarith [hkey, hc]
    · intro h; nlinarith [hkey, hc]

/-- Theorem 5 (elementary): tilted duct projected aperture. For `A0 > 0`, `0 < θ₁ < θ₂ ≤ π / 2`,
`0 < A0 cos θ₁ < A0` and `A0 cos θ₂ < A0 cos θ₁`. -/
theorem duct_tilt_aperture (A0 t1 t2 : ℝ)
    (hA0 : 0 < A0) (ht1 : 0 < t1) (h12 : t1 < t2) (ht2 : t2 ≤ Real.pi / 2) :
    (0 < A0 * Real.cos t1 ∧ A0 * Real.cos t1 < A0) ∧
    (A0 * Real.cos t2 < A0 * Real.cos t1) := by
  have hpi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos t1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_lt_of_le h12 ht2⟩
  have hcos_lt1 : Real.cos t1 < 1 := by
    have := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by exact ⟨le_rfl, le_of_lt Real.pi_pos⟩)
      (show t1 ∈ Set.Icc 0 Real.pi by
        exact ⟨le_of_lt ht1, le_of_lt (lt_of_lt_of_le h12 (le_trans ht2 (le_of_lt hpi)))⟩)
      ht1
    simpa using this
  have hcos_dec : Real.cos t2 < Real.cos t1 :=
    Real.strictAntiOn_cos
      (show t1 ∈ Set.Icc 0 Real.pi by
        exact ⟨le_of_lt ht1, le_of_lt (lt_of_lt_of_le h12 (le_trans ht2 (le_of_lt hpi)))⟩)
      (show t2 ∈ Set.Icc 0 Real.pi by
        exact ⟨le_of_lt (lt_trans ht1 h12), le_trans ht2 (le_of_lt hpi)⟩)
      h12
  exact ⟨⟨mul_pos hA0 hcos_pos, by nlinarith⟩, mul_lt_mul_of_pos_left hcos_dec hA0⟩

end Formal.Physics.BluffDisk
