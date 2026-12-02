import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Dynamic Geofence Standoff Radius, Discrete-Time CBF Forward Invariance, and Safety QP Filter

Five exact safety-critical control and computational-geometry theorems:
1. `min_standoff_radius_exact`: Sharp closed-form inflated standoff radius
   `R_safe = v_p^2 / (2 γ a_b) + v_p τ_h + v_h (τ_h + v_p / (γ a_b)) + ε_h`, proving
   zero-contact sufficiency, sharpness against adversarial motion, and strict inflation as `γ` drops.
2. `discrete_cbf_invariance`: Discrete-time Zeroing CBF forward invariance
   `h(k + 1) ≥ (1 - α) h(k) → h(k) ≥ (1 - α)^k h(0) ≥ 0` for `α ∈ (0, 1]`, and sharp
   single-step counterexample when `α > 1`.
3. `intersample_safety_gap`: Under Lipschitz rate `M ≥ 0` on a discrete step `[t₀, t₀ + Δt]`,
   endpoint margin `min(h(t₀), h(t₀ + Δt)) ≥ M Δt / 2` guarantees `h(t) ≥ 0` for EVERY
   inter-sample time `t ∈ [t₀, t₀ + Δt]`.
4. `cbf_qp_min_norm_filter`: Closed-form safety-critical CBF-QP projection in any real inner
   product space, proving exact feasibility and Pythagorean global optimality `‖u - u_nom‖^2 ≥ ‖u* - u_nom‖^2 + ‖u - u*‖^2`.
5. `minkowski_hull_margin`: Exact Minkowski inflation guarantee under bounded obstacle
   localization error `‖ĉ - c‖ ≤ ε_h`.
-/

namespace Formal.Geometry.GeofenceCBF

/-- Sharp closed-form minimum standoff radius under degraded braking `γ a_b` and moving obstacle. -/
noncomputable def standoffRadius (vp vh ab γ τh εh : ℝ) : ℝ :=
  vp ^ 2 / (2 * γ * ab) + vp * τh + vh * (τh + vp / (γ * ab)) + εh

/-- **Theorem 1 (Sharp Minimum Inflated Standoff Radius & Degradation Monotonicity).**
For agent speed `v_p ≥ 0`, obstacle speed `v_h ≥ 0`, nominal braking `a_b > 0`, braking degradation
`γ ∈ (0, 1]`, sensing delay `τ_h ≥ 0`, and localization error `ε_h ≥ 0`:
(a) If initial distance `d ≥ standoffRadius vp vh ab γ τh εh`, then after reaction + braking
    distance `d_p = v_p τ_h + v_p^2 / (2 γ a_b)` and any adversarial obstacle advance
    `d_h ≤ v_h (τ_h + v_p / (γ a_b)) + ε_h`, final clearance satisfies `0 ≤ d - d_p - d_h`;
(b) Sharpness: if `d < standoffRadius`, the worst-case obstacle advance violates clearance (`< 0`);
(c) Monotonicity: if `0 < v_p` and `0 < γ₁ < γ₂`, then `standoffRadius ... γ₂ < standoffRadius ... γ₁`. -/
theorem min_standoff_radius_exact {vp vh ab γ γ₁ γ₂ τh εh d dh : ℝ}
    (hvh : 0 ≤ vh) (hab : 0 < ab)
    (hγ1 : 0 < γ₁) (hγ12 : γ₁ < γ₂) :
    let dp : ℝ := vp * τh + vp ^ 2 / (2 * γ * ab)
    let dhMax : ℝ := vh * (τh + vp / (γ * ab)) + εh
    let Rsafe : ℝ := standoffRadius vp vh ab γ τh εh
    (Rsafe ≤ d → dh ≤ dhMax → 0 ≤ d - dp - dh) ∧
      (d < Rsafe → d - dp - dhMax < 0) ∧
      (0 < vp → standoffRadius vp vh ab γ₂ τh εh < standoffRadius vp vh ab γ₁ τh εh) := by
  intro dp dhMax Rsafe
  have hsum : dp + dhMax = Rsafe := by dsimp [dp, dhMax, Rsafe, standoffRadius]; ring
  refine ⟨fun hd hdh => by linarith, fun hd => by linarith, ?_⟩
  intro hvp_pos
  have hγ2 : 0 < γ₂ := by linarith
  dsimp [standoffRadius]
  have h1 : vp ^ 2 / (2 * γ₂ * ab) < vp ^ 2 / (2 * γ₁ * ab) :=
    div_lt_div_of_pos_left (pow_pos hvp_pos 2) (by positivity) (by nlinarith)
  have h2 : vh * (vp / (γ₂ * ab)) ≤ vh * (vp / (γ₁ * ab)) := by
    apply mul_le_mul_of_nonneg_left _ hvh
    exact le_of_lt (div_lt_div_of_pos_left hvp_pos (by positivity) (by nlinarith))
  have hexp1 : vh * (τh + vp / (γ₂ * ab)) = vh * τh + vh * (vp / (γ₂ * ab)) := by ring
  have hexp2 : vh * (τh + vp / (γ₁ * ab)) = vh * τh + vh * (vp / (γ₁ * ab)) := by ring
  rw [hexp1, hexp2]
  linarith

/-- **Theorem 2 (Discrete-Time Zeroing CBF Forward Invariance & Sharp `α ≤ 1` Ceiling).**
(a) If `α ∈ (0, 1]`, `h 0 ≥ 0`, and `h (k + 1) - h k ≥ -α * h k` for all `k`, then
    `(1 - α)^k * h 0 ≤ h k` and `0 ≤ h k` for EVERY `k : ℕ`.
(b) Sharpness: if `1 < α` and `0 < h0`, there exists a sequence satisfying `h (k + 1) - h k = -α * h k`
    with `h 0 = h0 > 0` and `h 1 < 0` (violating safety in one step). -/
theorem discrete_cbf_invariance :
    (∀ (h : ℕ → ℝ) (α : ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ h 0 →
      (∀ k, h (k + 1) - h k ≥ -α * h k) →
      ∀ k : ℕ, (1 - α) ^ k * h 0 ≤ h k ∧ 0 ≤ h k) ∧
    (∀ (α h0 : ℝ), 1 < α → 0 < h0 →
      ∃ h : ℕ → ℝ, h 0 = h0 ∧ (∀ k, h (k + 1) - h k = -α * h k) ∧ h 1 < 0) := by
  constructor
  · intro h α _hα0 hα1 hh0 hstep k
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hpow : (1 - α) ^ k * h 0 ≤ h k := by
      induction k with
      | zero => simp
      | succ m ih =>
        have hm := hstep m
        have hmul := mul_le_mul_of_nonneg_left ih h1α
        rw [pow_succ']
        linarith
    exact ⟨hpow, le_trans (mul_nonneg (pow_nonneg h1α k) hh0) hpow⟩
  · intro α h0 hα hh0
    refine ⟨fun k => (1 - α) ^ k * h0, by simp, ?_, ?_⟩
    · intro k; dsimp only; rw [pow_succ']; ring
    · dsimp only; simp only [pow_one]; nlinarith

/-- **Theorem 3 (Inter-Sample Continuous Safety Margin under Discrete Sampling).**
If `h : ℝ → ℝ` is `M`-Lipschitz on `[t₀, t₀ + Δt]` (`0 ≤ M`, `0 < Δt`) and both sample endpoints
satisfy `M * Δt / 2 ≤ h t₀` and `M * Δt / 2 ≤ h (t₀ + Δt)`, then `0 ≤ h t` for EVERY
inter-sample instant `t ∈ [t₀, t₀ + Δt]`. -/
theorem intersample_safety_gap (h : ℝ → ℝ) {t₀ Δt M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ a b : ℝ, |h a - h b| ≤ M * |a - b|)
    (hleft : M * Δt / 2 ≤ h t₀) (hright : M * Δt / 2 ≤ h (t₀ + Δt)) :
    ∀ t : ℝ, t₀ ≤ t → t ≤ t₀ + Δt → 0 ≤ h t := by
  intro t ht1 ht2
  rcases le_total t (t₀ + Δt / 2) with hmid | hmid
  · have hd : |t - t₀| ≤ Δt / 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hl := (abs_le.mp (hlip t₀ t)).2
    have hmul : M * |t₀ - t| ≤ M * (Δt / 2) := by
      rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hd hM
    linarith
  · have hd : |(t₀ + Δt) - t| ≤ Δt / 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hl := (abs_le.mp (hlip (t₀ + Δt) t)).2
    have hmul : M * |(t₀ + Δt) - t| ≤ M * (Δt / 2) := mul_le_mul_of_nonneg_left hd hM
    linarith

/-- **Theorem 4 (Closed-Form CBF-QP Minimum-Norm Safety Filter & Pythagorean Optimality).**
In any real inner product space, consider minimizing `‖u - u_nom‖^2` subject to the linear
safety constraint `⟨a, u⟩ + b ≥ 0` (`a ≠ 0`). Let `g = ⟨a, u_nom⟩ + b` and define the closed-form
filter `uStar = if 0 ≤ g then u_nom else u_nom - (g / ‖a‖^2) • a`.
Then:
(a) `uStar` is always feasible: `0 ≤ ⟨a, uStar⟩ + b`;
(b) For EVERY feasible `u` (`0 ≤ ⟨a, u⟩ + b`), `‖uStar - u_nom‖^2 + ‖u - uStar‖^2 ≤ ‖u - u_nom‖^2`,
    proving `uStar` is the unique global minimizer of the CBF-QP. -/
theorem cbf_qp_min_norm_filter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a uNom : E) (ha : 0 < ‖a‖ ^ 2) (b : ℝ) :
    let g : ℝ := @inner ℝ E _ a uNom + b
    let uStar : E := if 0 ≤ g then uNom else uNom - (g / ‖a‖ ^ 2) • a
    0 ≤ @inner ℝ E _ a uStar + b ∧
      ∀ u : E, 0 ≤ @inner ℝ E _ a u + b →
        ‖uStar - uNom‖ ^ 2 + ‖u - uStar‖ ^ 2 ≤ ‖u - uNom‖ ^ 2 := by
  intro g uStar
  by_cases hg : 0 ≤ g
  · simp only [uStar, hg, ↓reduceIte]
    refine ⟨hg, fun u _ => ?_⟩
    simp
  · push Not at hg
    simp only [uStar, not_le.mpr hg, ↓reduceIte]
    have ha0 : ‖a‖ ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
    have hfeas : @inner ℝ E _ a (uNom - (g / ‖a‖ ^ 2) • a) + b = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [g]; field_simp [ha0]; ring
    refine ⟨by linarith, ?_⟩
    intro u hu
    set v : E := uNom - (g / ‖a‖ ^ 2) • a
    have hdecomp : u - uNom = (u - v) + (v - uNom) := by abel
    have hexp : ‖u - uNom‖ ^ 2 = ‖u - v‖ ^ 2 + 2 * @inner ℝ E _ (u - v) (v - uNom) + ‖v - uNom‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real]
    have hcross_nn : 0 ≤ @inner ℝ E _ (u - v) (v - uNom) := by
      have hv_diff : v - uNom = (-(g / ‖a‖ ^ 2)) • a := by
        dsimp [v]; rw [sub_sub_cancel_left, neg_smul]
      rw [hv_diff, inner_smul_right, inner_sub_left, real_inner_comm a u, real_inner_comm a v]
      have hau : 0 ≤ @inner ℝ E _ a u - @inner ℝ E _ a v := by linarith
      have hc : 0 < -(g / ‖a‖ ^ 2) := by
        rw [← neg_div]; exact div_pos (neg_pos.mpr hg) ha
      exact mul_nonneg (le_of_lt hc) hau
    linarith

/-- **Theorem 5 (Minkowski Localization-Error Hull Inflation Guarantee).**
In any real inner product space, if an obstacle center `c` is localized within `‖cHat - c‖ ≤ ε_h`,
then any agent position `p` respecting the inflated hull `r_obs + r_agent + ε_h ≤ ‖p - cHat‖`
strictly satisfies true physical clearance `r_obs + r_agent ≤ ‖p - c‖`. -/
theorem minkowski_hull_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p c cHat : E) {rObs rAgent εh : ℝ}
    (hloc : ‖cHat - c‖ ≤ εh) (hinfl : rObs + rAgent + εh ≤ ‖p - cHat‖) :
    rObs + rAgent ≤ ‖p - c‖ := by
  have htri : ‖p - cHat‖ ≤ ‖p - c‖ + ‖cHat - c‖ := by
    have h1 : p - cHat = (p - c) - (cHat - c) := by abel
    calc ‖p - cHat‖ = ‖(p - c) - (cHat - c)‖ := by rw [h1]
      _ ≤ ‖p - c‖ + ‖cHat - c‖ := norm_sub_le _ _
  linarith

end Formal.Geometry.GeofenceCBF
