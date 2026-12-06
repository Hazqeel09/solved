import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Blind-window pursuit: reachable sets, minimax miss value, and elementary lemmas

Motivation (only): a pursuer that observes the other agent with delay `τ` must commit its
terminal position before the last `τ` seconds of the other agent's motion are known.

## Main results (real Banach space `E`)
Double-integrator dynamics `x'' = a(t)`, `‖a(t)‖ ≤ A` on `[0, τ]`, `x(0) = x₀`, `x'(0) = v₀`
(the state at the last observation).
* `reach_eq_closedBall`: the set of positions reachable at time `τ` is exactly the closed ball
  of radius `A τ² / 2` about the free-flight point `x₀ + τ v₀`.
* `evader_worst_miss`: against a pursuer position `y`, the worst evader control gives miss exactly
  `‖y - c_E‖ + r_E` (`Nontrivial E`).
* `blind_pursuit_value`: both agents double integrators, pursuer controlling blind during the
  window; the minimax miss is `V = max 0 (D - r_P) + r_E` (`D = ‖c_P - c_E‖`), guaranteed by a
  constant pursuer control; against every pursuer control some constant evader control forces miss `≥ V`.
* `blind_capture_iff`: capture within radius `R` is guaranteed iff `r_E ≤ R ∧ D ≤ r_P + (R - r_E)`.
* `evader_first_value`, `commit_order_gap`: if the evader commits first the value is
  `max 0 (D + r_E - r_P)`, strictly below `V` when `D < r_P` and `r_E > 0`; `no_pure_saddle` states that then no pair of admissible controls is a saddle point.

## Elementary lemmas (kept, relabelled)
`latency_sq_miss_floor` (two-point triangle inequality), `actuator_lag_penalty`,
`zem_capture_feasible`, `constant_accel_gap_closure` (formerly `maneuver_ratio_wall`),
`ballistic_coast_cutoff`.
-/

namespace Formal.Physics.DelayIntercept

/-- **Lemma 1 (two-point triangle-inequality bound).**
In a real inner product space, for any points `p_P`, `p_nom`, unit vector `e` (`‖e‖ = 1`),
`a_e ≥ 0` and any real `τ`, with `δ = a_e τ² / 2`:
(a) `δ ≤ max ‖p_P - (p_nom + δ • e)‖ ‖p_P - (p_nom - δ • e)‖`;
(b) `‖p_nom - (p_nom ± δ • e)‖ = δ`. -/
theorem latency_sq_miss_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (pP pNom e : E) (he : ‖e‖ = 1) {ae τ : ℝ} (hae : 0 ≤ ae) :
    let δ : ℝ := ae * τ ^ 2 / 2
    let pPlus : E := pNom + δ • e
    let pMinus : E := pNom - δ • e
    δ ≤ max ‖pP - pPlus‖ ‖pP - pMinus‖ ∧
      ‖pNom - pPlus‖ = δ ∧ ‖pNom - pMinus‖ = δ := by
  intro δ pPlus pMinus
  have hδ_nn : 0 ≤ δ := by positivity
  have hdiff : pPlus - pMinus = (2 * δ) • e := by
    dsimp [pPlus, pMinus]
    rw [two_mul, add_smul]
    abel
  have hnorm_diff : ‖pPlus - pMinus‖ = 2 * δ := by
    rw [hdiff, norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  have htri : 2 * δ ≤ ‖pP - pPlus‖ + ‖pP - pMinus‖ := by
    have h1 : pPlus - pMinus = (pP - pMinus) - (pP - pPlus) := by abel
    calc 2 * δ = ‖pPlus - pMinus‖ := hnorm_diff.symm
      _ = ‖(pP - pMinus) - (pP - pPlus)‖ := by rw [h1]
      _ ≤ ‖pP - pMinus‖ + ‖pP - pPlus‖ := norm_sub_le _ _
      _ = ‖pP - pPlus‖ + ‖pP - pMinus‖ := add_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · have hmax1 := le_max_left ‖pP - pPlus‖ ‖pP - pMinus‖
    have hmax2 := le_max_right ‖pP - pPlus‖ ‖pP - pMinus‖
    linarith
  · have h1 : pNom - pPlus = -(δ • e) := by dsimp [pPlus]; abel
    rw [h1, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hδ_nn]
  · have h1 : pNom - pMinus = δ • e := by dsimp [pMinus]; abel
    rw [h1, norm_smul, he, mul_one, Real.norm_of_nonneg hδ_nn]

/-- **Theorem 2 (First-Order Actuator-Lag Displacement Deficit).**
Under first-order motor lag `τ_a > 0`, a constant acceleration command `a_p > 0` yields actual
displacement `x(t) = a_p * (t^2 / 2 - τ_a * t + τ_a^2 * (1 - exp(-t / τ_a)))`.
For every `t > 0`, the ideal-minus-actual displacement deficit obeys
`a_p * t^2 / 2 - x(t) = a_p * τ_a * (t - τ_a * (1 - exp(-t / τ_a)))`,
and satisfies `0 < a_p * t^2 / 2 - x(t) < a_p * τ_a * t`. -/
theorem actuator_lag_penalty {ap τa t : ℝ} (hap : 0 < ap) (hτa : 0 < τa) (ht : 0 < t) :
    let x : ℝ := ap * (t ^ 2 / 2 - τa * t + τa ^ 2 * (1 - Real.exp (-t / τa)))
    ap * t ^ 2 / 2 - x = ap * τa * (t - τa * (1 - Real.exp (-t / τa))) ∧
      0 < ap * t ^ 2 / 2 - x ∧
      ap * t ^ 2 / 2 - x < ap * τa * t := by
  intro x
  have hid : ap * t ^ 2 / 2 - x = ap * τa * (t - τa * (1 - Real.exp (-t / τa))) := by
    dsimp [x]; ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hne : -t / τa ≠ 0 := ne_of_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτa)
    have hlt := Real.add_one_lt_exp hne
    rw [neg_div] at hlt
    have h1 : 1 - Real.exp (-t / τa) < t / τa := by rw [neg_div]; linarith
    have h2 : τa * (1 - Real.exp (-t / τa)) < t := by
      have hm := mul_lt_mul_of_pos_left h1 hτa
      have hc : τa * (t / τa) = t := mul_div_cancel₀ t (ne_of_gt hτa)
      linarith
    exact mul_pos (mul_pos hap hτa) (sub_pos.mpr h2)
  · rw [hid]
    have hexp_lt1 : Real.exp (-t / τa) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτa)
    have hpos : 0 < τa * (1 - Real.exp (-t / τa)) := mul_pos hτa (sub_pos.mpr hexp_lt1)
    nlinarith [mul_pos hap hτa]

/-- **Lemma 3 (algebraic equivalence).**
For `a_e > 0`, `m < R` and `τ ≥ 0`:
`a_e * τ^2 / 2 + m ≤ R ↔ τ ≤ √(2 * (R - m) / a_e)`. -/
theorem zem_capture_feasible {Rcap ae mNoise τeff : ℝ}
    (hae : 0 < ae) (hmargin : mNoise < Rcap) (hτ : 0 ≤ τeff) :
    ae * τeff ^ 2 / 2 + mNoise ≤ Rcap ↔ τeff ≤ Real.sqrt (2 * (Rcap - mNoise) / ae) := by
  have hrem : 0 < Rcap - mNoise := sub_pos.mpr hmargin
  have hrad_nn : 0 ≤ 2 * (Rcap - mNoise) / ae := by positivity
  constructor
  · intro h
    have hsq : τeff ^ 2 ≤ 2 * (Rcap - mNoise) / ae := by
      rw [le_div_iff₀ hae]
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hτ] at hrt
  · intro h
    have hsq := pow_le_pow_left₀ hτ h 2
    rw [Real.sq_sqrt hrad_nn] at hsq
    have hmul : τeff ^ 2 * ae ≤ 2 * (Rcap - mNoise) := (le_div_iff₀ hae).mp hsq
    linarith

/-- **Theorem 4 (Constant-Acceleration Gap Closure (elementary kinematics, not an Isaacs theorem)).**
From initial separation `d₀ > 0` and zero relative velocity:
(a) If `a_p ≤ a_e`, then for every horizon `T ≥ 0`, `d₀ + (a_e - a_p) * T^2 / 2 ≥ d₀ > 0`
    (indefinite evasion is always feasible).
(b) If `a_e < a_p`, setting `T* = √(2 * d₀ / (a_p - a_e))` closes the gap to zero exactly:
    `d₀ + (a_e - a_p) * (T*)^2 / 2 = 0`. -/
theorem constant_accel_gap_closure {d₀ ap ae : ℝ} (hd₀ : 0 < d₀) :
    (ap ≤ ae → ∀ T : ℝ, 0 < d₀ + (ae - ap) * T ^ 2 / 2) ∧
    (ae < ap → let Tstar : ℝ := Real.sqrt (2 * d₀ / (ap - ae))
      0 < Tstar ∧ d₀ + (ae - ap) * Tstar ^ 2 / 2 = 0) := by
  constructor
  · intro hle T
    have hnn : 0 ≤ (ae - ap) * T ^ 2 / 2 := by
      have : 0 ≤ ae - ap := sub_nonneg.mpr hle
      positivity
    linarith
  · intro hlt Tstar
    have hdiff : 0 < ap - ae := sub_pos.mpr hlt
    have hrad : 0 < 2 * d₀ / (ap - ae) := div_pos (by linarith) hdiff
    refine ⟨Real.sqrt_pos.mpr hrad, ?_⟩
    have hsq : Tstar ^ 2 = 2 * d₀ / (ap - ae) := Real.sq_sqrt (le_of_lt hrad)
    rw [hsq]
    field_simp [ne_of_gt hdiff]
    ring

/-- **Lemma 5 (algebraic equivalence).**
For positive `d₀`, `V_c`, `w`, `a_e`:
`a_e * (d₀ / V_c)^2 / 2 < w ↔ d₀ < V_c * √(2 * w / a_e)`. -/
theorem ballistic_coast_cutoff {d₀ Vc wAct ae : ℝ}
    (hd₀ : 0 < d₀) (hVc : 0 < Vc) (hw : 0 < wAct) (hae : 0 < ae) :
    ae * (d₀ / Vc) ^ 2 / 2 < wAct ↔ d₀ < Vc * Real.sqrt (2 * wAct / ae) := by
  have hrad : 0 < 2 * wAct / ae := div_pos (by linarith) hae
  have hVc2 : 0 < Vc ^ 2 := pow_pos hVc 2
  constructor
  · intro h
    have h1 : (d₀ / Vc) ^ 2 < 2 * wAct / ae := by
      rw [lt_div_iff₀ hae]
      linarith
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg (d₀ / Vc)) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    have h3 := (div_lt_iff₀ hVc).mp h2
    linarith
  · intro h
    have h1 : d₀ / Vc < Real.sqrt (2 * wAct / ae) := (div_lt_iff₀ hVc).mpr (by linarith)
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (le_of_lt hrad)] at h2
    have h3 : (d₀ / Vc) ^ 2 * ae < 2 * wAct := (lt_div_iff₀ hae).mp h2
    linarith

section Reach

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Velocity of the double integrator `x'' = a` with `x'(0) = v₀`: `v₀ + ∫₀ᵗ a`. -/
noncomputable def vel (v0 : E) (a : ℝ → E) (t : ℝ) : E := v0 + ∫ s in (0 : ℝ)..t, a s

/-- Position at time `τ` of `x'' = a`, `x(0) = x₀`, `x'(0) = v₀`: `x₀ + ∫₀^τ vel`. -/
noncomputable def pos (x0 v0 : E) (a : ℝ → E) (τ : ℝ) : E :=
  x0 + ∫ t in (0 : ℝ)..τ, vel v0 a t

/-- Admissible controls on `[0, τ]`: interval-integrable with `‖a(s)‖ ≤ A` for `s ∈ [0, τ]`. -/
def Admissible (A τ : ℝ) (a : ℝ → E) : Prop :=
  IntervalIntegrable a volume 0 τ ∧ ∀ s ∈ Set.Icc 0 τ, ‖a s‖ ≤ A

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem admissible_const {A τ : ℝ} {u : E} (hu : ‖u‖ ≤ A) : Admissible A τ (fun _ => u) :=
  ⟨intervalIntegrable_const, fun _ _ => hu⟩

omit [CompleteSpace E] in
/-- The primitive of an interval-integrable function is continuous, hence interval-integrable,
on `[0, τ]`. -/
theorem intervalIntegrable_primitive {a : ℝ → E} {τ : ℝ} (hint : IntervalIntegrable a volume 0 τ)
    (hτ : 0 ≤ τ) : IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..t, a s) volume 0 τ := by
  have h2 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := τ) (f := a)
    (μ := volume) (by
      rw [Set.uIcc_of_le hτ]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mp hint)
  rw [Set.uIcc_of_le hτ] at h2
  exact h2.intervalIntegrable_of_Icc hτ

/-- Displacement bound: every admissible control moves the endpoint by at most `A τ² / 2`
from free flight. -/
theorem pos_sub_le {A τ : ℝ} {a : ℝ → E} (h : Admissible A τ a) (hτ : 0 ≤ τ) (x0 v0 : E) :
    ‖pos x0 v0 a τ - (x0 + τ • v0)‖ ≤ A * τ ^ 2 / 2 := by
  obtain ⟨hint, hb⟩ := h
  have hw : ∀ t ∈ Set.Icc 0 τ, ‖∫ s in (0 : ℝ)..t, a s‖ ≤ A * t := by
    intro t ht
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := a)
      (C := A) (fun s hs => by
        rw [Set.uIoc_of_le ht.1] at hs
        exact hb s ⟨hs.1.le, hs.2.trans ht.2⟩)
    simpa [abs_of_nonneg ht.1] using h1
  have hcont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, a s) (Set.Icc 0 τ) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := τ) (f := a)
      (μ := volume) (by
        rw [Set.uIcc_of_le hτ]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mp hint)
    rwa [Set.uIcc_of_le hτ] at h2
  have hwint : IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..t, a s) volume 0 τ :=
    hcont.intervalIntegrable_of_Icc hτ
  have hsplit : pos x0 v0 a τ - (x0 + τ • v0) = ∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t, a s := by
    unfold pos vel
    rw [intervalIntegral.integral_add intervalIntegrable_const hwint, intervalIntegral.integral_const]
    simp only [sub_zero]
    abel
  rw [hsplit]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := τ)
    (f := fun t => ∫ s in (0 : ℝ)..t, a s) (g := fun t => A * t) hτ
    (Filter.Eventually.of_forall fun t ht => hw t ⟨ht.1.le, ht.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
  have h4 : ∫ t in (0 : ℝ)..τ, A * t = A * τ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith

/-- Constant control `u`: closed form of the endpoint. -/
theorem pos_const (x0 v0 u : E) (τ : ℝ) :
    pos x0 v0 (fun _ => u) τ = x0 + τ • v0 + (τ ^ 2 / 2) • u := by
  unfold pos vel
  have hint : IntervalIntegrable (fun t : ℝ => ∫ s in (0 : ℝ)..t, u) volume 0 τ := by
    simp only [intervalIntegral.integral_const, sub_zero]
    exact (continuous_id.smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint, intervalIntegral.integral_const]
  simp only [intervalIntegral.integral_const, sub_zero]
  rw [intervalIntegral.integral_smul_const, integral_id]
  have h2 : (τ ^ 2 - 0 ^ 2) / 2 = τ ^ 2 / 2 := by ring
  rw [h2, add_assoc]


/-- Monotonicity of the scalar endpoint in the control: if `f ≤ g` on `[0, τ]` (both
interval-integrable) then `pos x₀ v₀ f τ ≤ pos x₀ v₀ g τ`. -/
theorem pos_mono {f g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : IntervalIntegrable f volume 0 τ) (hg : IntervalIntegrable g volume 0 τ)
    (hfg : ∀ s ∈ Set.Icc 0 τ, f s ≤ g s) (x0 v0 : ℝ) :
    pos x0 v0 f τ ≤ pos x0 v0 g τ := by
  unfold pos vel
  have hinner : ∀ t ∈ Set.Icc 0 τ,
      ∫ s in (0 : ℝ)..t, f s ≤ ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    refine intervalIntegral.integral_mono_on ht.1 (hf.mono_set ?_) (hg.mono_set ?_)
      (fun s hs => hfg s ⟨hs.1, hs.2.trans ht.2⟩) <;>
    · rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hτ]
      exact Set.Icc_subset_Icc le_rfl ht.2
  have hF := intervalIntegrable_primitive hf hτ
  have hG := intervalIntegrable_primitive hg hτ
  have := intervalIntegral.integral_mono_on hτ
    (intervalIntegrable_const.add hF) (intervalIntegrable_const.add hG)
    (fun t ht => by show v0 + _ ≤ v0 + _; linarith [hinner t ht])
  linarith

/-- **Reachable set of the bounded-acceleration double integrator.**
For `A ≥ 0`, `τ > 0`, the set of endpoints `x(τ)` over admissible controls is exactly the closed
ball of radius `A τ² / 2` about `x₀ + τ v₀`. -/
theorem reach_eq_closedBall {A τ : ℝ} (_hA : 0 ≤ A) (hτ : 0 < τ) (x0 v0 : E) :
    {y | ∃ a : ℝ → E, Admissible A τ a ∧ pos x0 v0 a τ = y} =
      Metric.closedBall (x0 + τ • v0) (A * τ ^ 2 / 2) := by
  ext y
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact pos_sub_le ha hτ.le x0 v0
  · intro hy
    have hτ2 : 0 < τ ^ 2 / 2 := by positivity
    refine ⟨fun _ => (2 / τ ^ 2) • (y - (x0 + τ • v0)), admissible_const ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 2 / τ ^ 2 * ‖y - (x0 + τ • v0)‖ ≤ 2 / τ ^ 2 * (A * τ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ = A := by field_simp
    · rw [pos_const, smul_smul]
      have : τ ^ 2 / 2 * (2 / τ ^ 2) = 1 := by field_simp
      rw [this, one_smul]; abel

/-- Every point of the reachable ball is reached by a constant control of norm `≤ A`. -/
theorem exists_const_control {A τ : ℝ} (hτ : 0 < τ) (x0 v0 y : E)
    (hy : ‖y - (x0 + τ • v0)‖ ≤ A * τ ^ 2 / 2) :
    ∃ u : E, ‖u‖ ≤ A ∧ pos x0 v0 (fun _ => u) τ = y := by
  have hτ2 : 0 < τ ^ 2 / 2 := by positivity
  refine ⟨(2 / τ ^ 2) • (y - (x0 + τ • v0)), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 / τ ^ 2 * ‖y - (x0 + τ • v0)‖ ≤ 2 / τ ^ 2 * (A * τ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = A := by field_simp
  · rw [pos_const, smul_smul]
    have : τ ^ 2 / 2 * (2 / τ ^ 2) = 1 := by field_simp
    rw [this, one_smul]; abel

omit [CompleteSpace E] in
/-- Unit-direction decomposition (needs a non-trivial space). -/
theorem exists_unit_dir [Nontrivial E] (v : E) : ∃ w : E, ‖w‖ = 1 ∧ v = ‖v‖ • w := by
  by_cases h : v = 0
  · obtain ⟨w, hw⟩ := exists_norm_eq E (zero_le_one' ℝ)
    exact ⟨w, hw, by simp [h]⟩
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr h
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- Worst-case miss against a committed pursuer position `y`: for every admissible evader control
the miss is at most `‖y - c_E‖ + r_E`, and some constant control attains it. -/
theorem evader_worst_miss [Nontrivial E] {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) (y x0 v0 : E) :
    (∀ a : ℝ → E, Admissible A τ a →
        ‖y - pos x0 v0 a τ‖ ≤ ‖y - (x0 + τ • v0)‖ + A * τ ^ 2 / 2) ∧
      ∃ u : E, ‖u‖ ≤ A ∧
        ‖y - pos x0 v0 (fun _ => u) τ‖ = ‖y - (x0 + τ • v0)‖ + A * τ ^ 2 / 2 := by
  constructor
  · intro a ha
    have h := pos_sub_le ha hτ.le x0 v0
    calc ‖y - pos x0 v0 a τ‖ = ‖(y - (x0 + τ • v0)) - (pos x0 v0 a τ - (x0 + τ • v0))‖ := by
          congr 1; abel
      _ ≤ ‖y - (x0 + τ • v0)‖ + ‖pos x0 v0 a τ - (x0 + τ • v0)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  · obtain ⟨w, hw, hdir⟩ := exists_unit_dir (y - (x0 + τ • v0))
    set r : ℝ := A * τ ^ 2 / 2 with hr
    have hr0 : 0 ≤ r := by positivity
    refine ⟨(-(2 / τ ^ 2 * r)) • w, ?_, ?_⟩
    · rw [norm_smul, hw, mul_one, norm_neg, Real.norm_of_nonneg (by positivity)]
      have : 2 / τ ^ 2 * r = A := by rw [hr]; field_simp
      linarith
    · rw [pos_const, smul_smul]
      have : τ ^ 2 / 2 * -(2 / τ ^ 2 * r) = -r := by field_simp
      rw [this]
      have h2 : y - (x0 + τ • v0 + (-r) • w) = (‖y - (x0 + τ • v0)‖ + r) • w := by
        rw [add_smul, ← hdir]; simp only [neg_smul]; abel
      rw [h2, norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]

omit [CompleteSpace E] in
/-- Distance from a point to a ball: points of `closedBall c r` are at distance at least
`max 0 (‖c - z‖ - r)` from `z`, and the value is attained. -/
theorem ball_dist {c z : E} {r : ℝ} (hr : 0 ≤ r) :
    (∀ y : E, ‖y - c‖ ≤ r → max 0 (‖c - z‖ - r) ≤ ‖y - z‖) ∧
      ∃ y : E, ‖y - c‖ ≤ r ∧ ‖y - z‖ = max 0 (‖c - z‖ - r) := by
  constructor
  · intro y hy
    refine max_le (norm_nonneg _) ?_
    have : ‖c - z‖ ≤ ‖c - y‖ + ‖y - z‖ := by
      calc ‖c - z‖ = ‖(c - y) + (y - z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev c y] at this
    linarith
  · by_cases hD : ‖c - z‖ ≤ r
    · refine ⟨z, ?_, ?_⟩
      · rw [norm_sub_rev]; exact hD
      · simp [max_eq_left (by linarith : ‖c - z‖ - r ≤ 0)]
    · push Not at hD
      have hDpos : 0 < ‖c - z‖ := lt_of_le_of_lt hr hD
      refine ⟨c + (r / ‖c - z‖) • (z - c), ?_, ?_⟩
      · have : c + (r / ‖c - z‖) • (z - c) - c = (r / ‖c - z‖) • (z - c) := by abel
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev z c]
        field_simp; exact le_refl _
      · have : c + (r / ‖c - z‖) • (z - c) - z = (1 - r / ‖c - z‖) • (c - z) := by
          rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
        rw [this, norm_smul, Real.norm_of_nonneg, max_eq_right (by linarith)]
        · field_simp
        · rw [sub_nonneg, div_le_one hDpos]; exact hD.le

/-- **Blind-window pursuit value** (zero-sum game, both agents bounded-acceleration double
integrators, pursuer open-loop during a window of length `τ`, evader adversarial).
With `c_P = x_P + τ v_P`, `c_E = x_E + τ v_E`, `r_P = A_P τ²/2`, `r_E = A_E τ²/2`, `D = ‖c_P - c_E‖`,
`V = max 0 (D - r_P) + r_E`:
(a) some pursuer control guarantees miss `≤ V` against every evader control;
(b) against every pursuer control some evader control forces miss `≥ V`. -/
theorem blind_pursuit_value [Nontrivial E] {AP AE τ : ℝ} (hAP : 0 ≤ AP) (hAE : 0 ≤ AE)
    (hτ : 0 < τ) (xP vP xE vE : E) :
    (∃ u : E, ‖u‖ ≤ AP ∧ ∀ a : ℝ → E, Admissible AE τ a →
        ‖pos xP vP (fun _ => u) τ - pos xE vE a τ‖ ≤
          max 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ - AP * τ ^ 2 / 2) + AE * τ ^ 2 / 2) ∧
    (∀ b : ℝ → E, Admissible AP τ b → ∃ u : E, ‖u‖ ≤ AE ∧
        max 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ - AP * τ ^ 2 / 2) + AE * τ ^ 2 / 2 ≤
          ‖pos xP vP b τ - pos xE vE (fun _ => u) τ‖) := by
  have hrP : 0 ≤ AP * τ ^ 2 / 2 := by positivity
  obtain ⟨hlow, y, hy, hyd⟩ := ball_dist (c := xP + τ • vP) (z := xE + τ • vE) hrP
  constructor
  · obtain ⟨u, hu, hpos⟩ := exists_const_control hτ xP vP y hy
    refine ⟨u, hu, fun a ha => ?_⟩
    have h := (evader_worst_miss hAE hτ y xE vE).1 a ha
    rw [hyd] at h
    rw [hpos]
    exact h
  · intro b hb
    have hmem := pos_sub_le hb hτ.le xP vP
    obtain ⟨u, hu, haeq⟩ := (evader_worst_miss hAE hτ (pos xP vP b τ) xE vE).2
    exact ⟨u, hu, by rw [haeq]; linarith [hlow (pos xP vP b τ) hmem]⟩

/-- **Guaranteed capture under a blind window.** Some pursuer control guarantees miss `≤ R`
against all evader controls iff `r_E ≤ R` and `D ≤ r_P + (R - r_E)`. -/
theorem blind_capture_iff [Nontrivial E] {AP AE τ R : ℝ} (hAP : 0 ≤ AP) (hAE : 0 ≤ AE)
    (hτ : 0 < τ) (xP vP xE vE : E) :
    (∃ b : ℝ → E, Admissible AP τ b ∧ ∀ a : ℝ → E, Admissible AE τ a →
        ‖pos xP vP b τ - pos xE vE a τ‖ ≤ R) ↔
      (AE * τ ^ 2 / 2 ≤ R ∧
        ‖(xP + τ • vP) - (xE + τ • vE)‖ ≤ AP * τ ^ 2 / 2 + (R - AE * τ ^ 2 / 2)) := by
  obtain ⟨⟨u, hu, hbd⟩, hsecond⟩ := blind_pursuit_value hAP hAE hτ xP vP xE vE
  have hrE : 0 ≤ AE * τ ^ 2 / 2 := by positivity
  constructor
  · rintro ⟨b', hb', hR⟩
    obtain ⟨u2, hu2, hge⟩ := hsecond b' hb'
    have hV := hge.trans (hR _ (admissible_const hu2))
    have h0 : 0 ≤ max 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ - AP * τ ^ 2 / 2) := le_max_left _ _
    have hD := le_max_right 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ - AP * τ ^ 2 / 2)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => u, admissible_const hu, fun a ha => (hbd a ha).trans ?_⟩
    have : max 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ - AP * τ ^ 2 / 2) ≤ R - AE * τ ^ 2 / 2 :=
      max_le (by linarith) (by linarith)
    linarith

/-- **Evader-commits-first value.** If the evader's control is fixed first and the pursuer
answers (still with no feedback inside the window), the value is `W = max 0 (D + r_E - r_P)`:
every evader control admits a pursuer reply with miss `≤ W`, and some evader control forces
miss `≥ W` against every pursuer control. -/
theorem evader_first_value [Nontrivial E] {AP AE τ : ℝ} (hAP : 0 ≤ AP) (hAE : 0 ≤ AE)
    (hτ : 0 < τ) (xP vP xE vE : E) :
    (∀ a : ℝ → E, Admissible AE τ a → ∃ u : E, ‖u‖ ≤ AP ∧
        ‖pos xP vP (fun _ => u) τ - pos xE vE a τ‖ ≤
          max 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ + AE * τ ^ 2 / 2 - AP * τ ^ 2 / 2)) ∧
    (∃ u : E, ‖u‖ ≤ AE ∧ ∀ b : ℝ → E, Admissible AP τ b →
        max 0 (‖(xP + τ • vP) - (xE + τ • vE)‖ + AE * τ ^ 2 / 2 - AP * τ ^ 2 / 2) ≤
          ‖pos xP vP b τ - pos xE vE (fun _ => u) τ‖) := by
  have hrP : 0 ≤ AP * τ ^ 2 / 2 := by positivity
  constructor
  · intro a ha
    obtain ⟨-, y, hy, hyd⟩ := ball_dist (c := xP + τ • vP) (z := pos xE vE a τ) hrP
    obtain ⟨u, hu, hpos⟩ := exists_const_control hτ xP vP y hy
    refine ⟨u, hu, ?_⟩
    rw [hpos, hyd]
    have h := pos_sub_le ha hτ.le xE vE
    have : ‖(xP + τ • vP) - pos xE vE a τ‖ ≤
        ‖(xP + τ • vP) - (xE + τ • vE)‖ + AE * τ ^ 2 / 2 := by
      calc _ = ‖((xP + τ • vP) - (xE + τ • vE)) - (pos xE vE a τ - (xE + τ • vE))‖ := by
            congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    exact max_le_max le_rfl (by linarith)
  · obtain ⟨w, hw, hdir⟩ := exists_unit_dir ((xE + τ • vE) - (xP + τ • vP))
    set r : ℝ := AE * τ ^ 2 / 2 with hr
    have hr0 : 0 ≤ r := by positivity
    refine ⟨(2 / τ ^ 2 * r) • w, ?_, fun b hb => ?_⟩
    · rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]
      have : 2 / τ ^ 2 * r = AE := by rw [hr]; field_simp
      linarith
    · rw [pos_const, smul_smul]
      have h1 : τ ^ 2 / 2 * (2 / τ ^ 2 * r) = r := by field_simp
      rw [h1]
      have hfar : ‖(xE + τ • vE + r • w) - (xP + τ • vP)‖ =
          ‖(xP + τ • vP) - (xE + τ • vE)‖ + r := by
        have : (xE + τ • vE + r • w) - (xP + τ • vP) =
            (‖(xE + τ • vE) - (xP + τ • vP)‖ + r) • w := by
          rw [add_smul, ← hdir]; abel
        rw [this, norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      have hmem := pos_sub_le hb hτ.le xP vP
      have : ‖(xE + τ • vE + r • w) - (xP + τ • vP)‖ ≤
          ‖(xE + τ • vE + r • w) - pos xP vP b τ‖ + AP * τ ^ 2 / 2 := by
        calc _ = ‖((xE + τ • vE + r • w) - pos xP vP b τ) + (pos xP vP b τ - (xP + τ • vP))‖ := by
              congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      rw [norm_sub_rev (pos xP vP b τ)]
      refine max_le (norm_nonneg _) ?_
      linarith

/-- **Value gap.** If `D < r_P` and `r_E > 0` the evader-first value `W` is strictly
below the pursuer-first value `V`. -/
theorem commit_order_gap {D rP rE : ℝ} (hD : D < rP) (hrE : 0 < rE) :
    max 0 (D + rE - rP) < max 0 (D - rP) + rE := by
  rw [max_eq_left (by linarith : D - rP ≤ 0)]
  exact max_lt (by linarith) (by linarith)

/-- **No pure saddle point.** If `D < r_P` and `r_E > 0` there is no pair of admissible controls
`(b, a)` with `miss(b, a') ≤ miss(b, a)` for all admissible `a'` and `miss(b, a) ≤ miss(b', a)` for
all admissible `b'`. -/
theorem no_pure_saddle [Nontrivial E] {AP AE τ : ℝ} (hAP : 0 ≤ AP) (hAE : 0 ≤ AE) (hτ : 0 < τ)
    (xP vP xE vE : E)
    (hD : ‖(xP + τ • vP) - (xE + τ • vE)‖ < AP * τ ^ 2 / 2) (hrE : 0 < AE * τ ^ 2 / 2) :
    ¬ ∃ b a : ℝ → E, Admissible AP τ b ∧ Admissible AE τ a ∧
      (∀ a' : ℝ → E, Admissible AE τ a' →
        ‖pos xP vP b τ - pos xE vE a' τ‖ ≤ ‖pos xP vP b τ - pos xE vE a τ‖) ∧
      (∀ b' : ℝ → E, Admissible AP τ b' →
        ‖pos xP vP b τ - pos xE vE a τ‖ ≤ ‖pos xP vP b' τ - pos xE vE a τ‖) := by
  rintro ⟨b, a, hb, ha, h1, h2⟩
  obtain ⟨u, hu, hV⟩ := (blind_pursuit_value hAP hAE hτ xP vP xE vE).2 b hb
  obtain ⟨u2, hu2, hW⟩ := (evader_first_value hAP hAE hτ xP vP xE vE).1 a ha
  have e1 := h1 _ (admissible_const hu)
  have e2 := h2 _ (admissible_const hu2)
  have := commit_order_gap hD hrE
  linarith

end Reach

end Formal.Physics.DelayIntercept
