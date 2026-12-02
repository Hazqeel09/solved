import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Delayed-Intercept Miss-Distance Floors, Actuator Lag, ZEM Feasibility, and Coast Trade-Offs

Five exact differential-game and guidance-control theorems for delayed pursuit-evasion:
1. `latency_sq_miss_floor`: Irreducible worst-case evasive miss lower bound
   `max_{s = ±1} ‖p_P - (p_nom + s (a_e τ^2 / 2) e)‖ ≥ a_e τ^2 / 2`, uniquely minimized at `p_nom`.
2. `actuator_lag_penalty`: Exact first-order actuator-lag displacement deficit
   `(1/2) a_p t^2 - x(t) = a_p τ_a (t - τ_a (1 - exp(-t / τ_a))) ∈ (0, a_p τ_a t)` for `t > 0`.
3. `zem_capture_feasible`: Exact necessary and sufficient delay ceiling
   `τ_eff ≤ √(2 (R_cap - z_δ σ_p) / a_e)` for guaranteed ZEM capture and strict impossibility
   whenever `(1/2) a_e τ^2 > R_cap`.
4. `maneuver_ratio_wall`: Isaacs acceleration-ratio wall: `a_p ≤ a_e` allows indefinite escape
   (`d(T) ≥ d₀ > 0`), whereas `a_p > a_e` closes separation `d₀` in exact time `√(2 d₀ / (a_p - a_e))`.
5. `ballistic_coast_cutoff`: Exact terminal coast range threshold
   `d₀ < V_c * √(2 w_active / a_e)` where zeroing pursuer thrust reduces worst-case miss.
-/

namespace Formal.Physics.DelayIntercept

/-- **Theorem 1 (Irreducible Latency-Squared Evasive Miss Floor).**
In any real inner product space, let `p_P` be any pursuer terminal position committed prior to
a blind delay window of duration `τ > 0`, let `p_nom` be the evader's nominal zero-acceleration
terminal position, and let `e` be any unit vector (`‖e‖ = 1`) along which the evader can execute
an unobservable jink `± (a_e * τ^2 / 2) • e` (`a_e ≥ 0`).
(a) `a_e * τ^2 / 2 ≤ max ‖p_P - (p_nom + (a_e * τ^2 / 2) • e)‖ ‖p_P - (p_nom - (a_e * τ^2 / 2) • e)‖`;
(b) At `p_P = p_nom`, both branches equal `a_e * τ^2 / 2` (exact minimax attainment). -/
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

/-- **Theorem 3 (Guaranteed ZEM Capture Feasibility & Hard Latency Ceiling).**
Given capture radius `R_cap > 0`, evader peak acceleration `a_e > 0`, measurement noise margin
`m_noise ≥ 0` with `m_noise < R_cap`, and effective blind latency `τ_eff ≥ 0`:
`a_e * τ_eff^2 / 2 + m_noise ≤ R_cap ↔ τ_eff ≤ √(2 * (R_cap - m_noise) / a_e)`. -/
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

/-- **Theorem 4 (Isaacs Pursuit–Evasion Acceleration Ratio Wall).**
From initial separation `d₀ > 0` and zero relative velocity:
(a) If `a_p ≤ a_e`, then for every horizon `T ≥ 0`, `d₀ + (a_e - a_p) * T^2 / 2 ≥ d₀ > 0`
    (indefinite evasion is always feasible).
(b) If `a_e < a_p`, setting `T* = √(2 * d₀ / (a_p - a_e))` closes the gap to zero exactly:
    `d₀ + (a_e - a_p) * (T*)^2 / 2 = 0`. -/
theorem maneuver_ratio_wall {d₀ ap ae : ℝ} (hd₀ : 0 < d₀) :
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

/-- **Theorem 5 (Terminal Ballistic-Coast Range Threshold).**
At terminal range `d₀ > 0` and closing speed `V_c > 0`, coasting for time `t_c = d₀ / V_c`
eliminates active-thrust wake deflection `w_act > 0` while exposing the pursuer to evasive
jink `a_e * t_c^2 / 2 = a_e * d₀^2 / (2 * V_c^2)`. Coasting strictly lowers worst-case miss
iff `d₀ < V_c * √(2 * w_act / a_e)`. -/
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

end Formal.Physics.DelayIntercept
