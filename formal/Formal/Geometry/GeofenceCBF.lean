import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Discrete-time control barrier functions, standoff kinematics, sampling margin, and the QP filter

Part I (algebraic lemmas, kept under their original names):
1. `min_standoff_radius_exact`: the closed form `standoffRadius` splits as stopping distance plus
   obstacle advance (arithmetic), and is strictly decreasing in the braking factor `γ`.
   The kinematic content is Theorem 9 of Part II.
2. `discrete_cbf_invariance`: `h(k+1) ≥ (1-α) h(k)` with `α ∈ [0,1]` gives `h(k) ≥ (1-α)^k h(0) ≥ 0`;
   for `α > 1` the equality sequence has `h 1 < 0`.
3. `intersample_safety_gap`: `M`-Lipschitz `h` with endpoint values `≥ M Δt / 2` is nonnegative
   between the samples.
4. `cbf_qp_min_norm_filter`: the half-space projection is feasible and satisfies the Pythagorean
   inequality.
5. `minkowski_hull_margin`: triangle inequality for localization-error inflation.

Part II (system-level statements, Theorems 6-16): invariance for an arbitrary system, attainment
of the rate, the threshold `α ≤ 1` for the integrator, standoff radius derived from
reaction-plus-braking kinematics (both directions), Lipschitz constant of a barrier along a
trajectory, sharpness of `M Δt / 2`, sampled-data safety for all real times, uniqueness and optimal
value of the QP filter, its nonexpansiveness, and closed-loop safety under the filter.
All are proved from the stated hypotheses; none is a modelling hypothesis in disguise.
-/

namespace Formal.Geometry.GeofenceCBF

/-- Closed-form standoff radius under degraded braking `γ a_b` and a moving obstacle. -/
noncomputable def standoffRadius (vp vh ab γ τh εh : ℝ) : ℝ :=
  vp ^ 2 / (2 * γ * ab) + vp * τh + vh * (τh + vp / (γ * ab)) + εh

/-- **Theorem 1 (Standoff radius arithmetic and degradation monotonicity; algebraic).**
For `v_h ≥ 0`, `a_b > 0` (other parameters arbitrary reals in (a), (b)); in (c) `0 < γ₁ < γ₂`:
(a) If initial distance `d ≥ standoffRadius vp vh ab γ τh εh`, then after reaction + braking
    distance `d_p = v_p τ_h + v_p^2 / (2 γ a_b)` and any adversarial obstacle advance
    `d_h ≤ v_h (τ_h + v_p / (γ a_b)) + ε_h`, final clearance satisfies `0 ≤ d - d_p - d_h`;
(b) if `d < standoffRadius`, clearance against the maximal advance `dhMax` is negative (this is
    arithmetic given the definition; see `standoff_horizon_safe_iff` for the kinematic statement);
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

/-- **Theorem 2 (Discrete-time CBF forward invariance for a real sequence).**
(a) If `α ∈ [0, 1]`, `h 0 ≥ 0`, and `h (k + 1) - h k ≥ -α * h k` for all `k`, then
    `(1 - α)^k * h 0 ≤ h k` and `0 ≤ h k` for EVERY `k : ℕ`.
(b) if `1 < α` and `0 < h0`, there exists a sequence satisfying `h (k + 1) - h k = -α * h k`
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

/-- **Theorem 3 (Inter-sample margin; cf. Breeden, Garg, Panagou 2021, arXiv:2103.03677).**
If `h : ℝ → ℝ` is globally `M`-Lipschitz (`0 ≤ M`) and both sample endpoints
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

/-- **Theorem 4 (Closed-form half-space projection: feasibility and Pythagorean inequality).**
In any real inner product space, consider minimizing `‖u - u_nom‖^2` subject to the linear
safety constraint `⟨a, u⟩ + b ≥ 0` (`a ≠ 0`). Let `g = ⟨a, u_nom⟩ + b` and define the closed-form
filter `uStar = if 0 ≤ g then u_nom else u_nom - (g / ‖a‖^2) • a`.
Then:
(a) `uStar` is always feasible: `0 ≤ ⟨a, uStar⟩ + b`;
(b) For EVERY feasible `u` (`0 ≤ ⟨a, u⟩ + b`), `‖uStar - u_nom‖^2 + ‖u - uStar‖^2 ≤ ‖u - u_nom‖^2`,
    giving global optimality; uniqueness is `qp_filter_unique_minimizer`. -/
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

/-- **Theorem 5 (Localization-error inflation; triangle inequality).**
In any real inner product space, if an obstacle center `c` is localized within `‖cHat - c‖ ≤ ε_h`,
then any agent position `p` respecting the inflated hull `r_obs + r_agent + ε_h ≤ ‖p - cHat‖`
satisfies true physical clearance `r_obs + r_agent ≤ ‖p - c‖`. -/
theorem minkowski_hull_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p c cHat : E) {rObs rAgent εh : ℝ}
    (hloc : ‖cHat - c‖ ≤ εh) (hinfl : rObs + rAgent + εh ≤ ‖p - cHat‖) :
    rObs + rAgent ≤ ‖p - c‖ := by
  have htri : ‖p - cHat‖ ≤ ‖p - c‖ + ‖cHat - c‖ := by
    have h1 : p - cHat = (p - c) - (cHat - c) := by abel
    calc ‖p - cHat‖ = ‖(p - c) - (cHat - c)‖ := by rw [h1]
      _ ≤ ‖p - c‖ + ‖cHat - c‖ := norm_sub_le _ _
  linarith


/-! ## Part II: system-level discrete-time CBF, derived standoff kinematics, derived sampling margin,
and QP filter properties.  Everything below is proved from the stated hypotheses. -/

/-- **Theorem 6 (Discrete-time CBF forward invariance for an arbitrary system).**
For any dynamics `x (k+1) = f (x k) (u k)`, barrier `h`, and `α ∈ [0, 1]`: if every applied input
satisfies the CBF condition `(1 - α) * h (x k) ≤ h (f (x k) (u k))` and `0 ≤ h (x 0)`, then
`(1 - α)^k * h (x 0) ≤ h (x k)` and `0 ≤ h (x k)` for all `k`.
(Agrawal and Sreenath 2017 for the condition; the proof is the one-line induction of Theorem 2.) -/
theorem dcbf_system_invariance {X U : Type*} (f : X → U → X) (h : X → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℕ → X) (u : ℕ → U)
    (hdyn : ∀ k, x (k + 1) = f (x k) (u k))
    (hcbf : ∀ k, (1 - α) * h (x k) ≤ h (f (x k) (u k))) (h0 : 0 ≤ h (x 0)) :
    ∀ k : ℕ, (1 - α) ^ k * h (x 0) ≤ h (x k) ∧ 0 ≤ h (x k) := by
  refine discrete_cbf_invariance.1 (fun k => h (x k)) α hα0 hα1 h0 (fun k => ?_)
  have := hcbf k
  rw [← hdyn k] at this
  linarith

/-- **Theorem 7 (The rate `(1 - α)^k` is attained).** For every real `α` and `h0`, the scalar
system `x ↦ (1 - α) x` satisfies the CBF condition with equality at every step and its barrier
value is exactly `(1 - α)^k * h0`. -/
theorem dcbf_bound_attained (α h0 : ℝ) :
    ∃ x : ℕ → ℝ, x 0 = h0 ∧ (∀ k, x (k + 1) = (1 - α) * x k) ∧
      ∀ k, x k = (1 - α) ^ k * h0 := by
  refine ⟨fun k => (1 - α) ^ k * h0, by simp, fun k => ?_, fun k => rfl⟩
  dsimp only
  rw [pow_succ']; ring

/-- **Theorem 8 (Threshold `α ≤ 1` for the scalar integrator `x⁺ = x + u`, `h x = x`).**
The safe set `{x ≥ 0}` is preserved in one step by every input satisfying the CBF condition
`(1 - α) x ≤ x + u` iff `α ≤ 1`.  For `α > 1` the admissible input `u = -α x` leaves the safe set
from any `x > 0`. -/
theorem integrator_cbf_threshold (α : ℝ) :
    (∀ x u : ℝ, 0 ≤ x → (1 - α) * x ≤ x + u → 0 ≤ x + u) ↔ α ≤ 1 := by
  constructor
  · intro H
    by_contra hα
    push Not at hα
    have := H 1 (-α) (by norm_num) (by linarith)
    linarith
  · intro hα x u hx hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hα) hx]

/-- Position of an agent that travels at speed `vp` for the reaction time `τ`, then brakes with
constant deceleration `a`. -/
noncomputable def agentPos (vp a τ t : ℝ) : ℝ :=
  if t ≤ τ then vp * t else vp * τ + vp * (t - τ) - a / 2 * (t - τ) ^ 2

/-- Total stopping distance `vp τ + vp² / (2 a)` equals the position at the stopping time
`τ + vp / a`. -/
theorem agentPos_stop {vp a τ : ℝ} (hvp : 0 ≤ vp) (ha : 0 < a) :
    agentPos vp a τ (τ + vp / a) = vp * τ + vp ^ 2 / (2 * a) := by
  unfold agentPos
  split_ifs with h
  · have h1 : vp / a ≤ 0 := by linarith
    have h2 : 0 ≤ vp / a := div_nonneg hvp ha.le
    have h3 : vp / a = 0 := le_antisymm h1 h2
    have hv : vp = 0 := by
      rcases div_eq_zero_iff.mp h3 with h | h
      · exact h
      · linarith
    subst hv; simp
  · field_simp
    ring

/-- At no time does the agent pass its stopping distance `vp τ + vp² / (2 a)`. -/
theorem agentPos_le_stop {vp a τ t : ℝ} (hvp : 0 ≤ vp) (ha : 0 < a) :
    agentPos vp a τ t ≤ vp * τ + vp ^ 2 / (2 * a) := by
  have hq : 0 ≤ vp ^ 2 / (2 * a) := by positivity
  unfold agentPos
  split_ifs with h
  · nlinarith
  · have hkey : vp ^ 2 / (2 * a) - vp * (t - τ) + a / 2 * (t - τ) ^ 2
        = a / 2 * (vp / a - (t - τ)) ^ 2 := by
      field_simp; ring
    have : 0 ≤ a / 2 * (vp / a - (t - τ)) ^ 2 := by positivity
    linarith

/-- **Theorem 9 (Standoff radius from kinematics; both directions).**
Agent: speed `vp ≥ 0`, reaction time `τ ≥ 0`, then constant deceleration `γ * ab` (`ab, γ > 0`)
until rest at time `T = τ + vp / (γ ab)`.  Obstacle: its advance toward the agent satisfies
`xh t ≤ vh t + ε` on `[0, T]` (`vh ≥ 0`; `ε` models localization error and may have either sign).  Then
the clearance `d - agentPos t - xh t` is nonnegative on all of `[0, T]` for EVERY such obstacle
motion if and only if `standoffRadius vp vh ab γ τ ε ≤ d`.  (The "only if" direction uses the
explicit worst case `xh t = vh t + ε` at time `T`.) -/
theorem standoff_horizon_safe_iff {vp vh ab γ τ ε d : ℝ} (hvp : 0 ≤ vp) (hvh : 0 ≤ vh)
    (hab : 0 < ab) (hγ : 0 < γ) (hτ : 0 ≤ τ) :
    (∀ xh : ℝ → ℝ, (∀ t, 0 ≤ t → t ≤ τ + vp / (γ * ab) → xh t ≤ vh * t + ε) →
        ∀ t, 0 ≤ t → t ≤ τ + vp / (γ * ab) → 0 ≤ d - agentPos vp (γ * ab) τ t - xh t) ↔
      standoffRadius vp vh ab γ τ ε ≤ d := by
  have ha : 0 < γ * ab := mul_pos hγ hab
  have hT : 0 ≤ τ + vp / (γ * ab) := by
    have := div_nonneg hvp ha.le; linarith
  have hR : standoffRadius vp vh ab γ τ ε
      = (vp * τ + vp ^ 2 / (2 * (γ * ab))) + (vh * (τ + vp / (γ * ab)) + ε) := by
    unfold standoffRadius; field_simp; ring
  constructor
  · intro H
    have := H (fun t => vh * t + ε) (fun _ _ _ => le_rfl) _ hT le_rfl
    rw [agentPos_stop hvp ha] at this
    rw [hR]; linarith
  · intro H xh hxh t ht0 htT
    have h1 := agentPos_le_stop (τ := τ) (t := t) hvp ha
    have h2 := hxh t ht0 htT
    have h3 : vh * t ≤ vh * (τ + vp / (γ * ab)) := mul_le_mul_of_nonneg_left htT hvh
    rw [hR] at H
    linarith

/-- **Theorem 10 (Lipschitz constant of a barrier along a trajectory).**
If `H` is `L`-Lipschitz and the trajectory has speed bound `V` (`‖x s - x t‖ ≤ V |s - t|`), then
`H ∘ x` is `L * V`-Lipschitz.  This derives the constant `M` used in Theorem 3. -/
theorem lipschitz_comp_traj {E : Type*} [NormedAddCommGroup E] (H : E → ℝ) (x : ℝ → E)
    {L V : ℝ} (hL : 0 ≤ L) (hH : ∀ p q, |H p - H q| ≤ L * ‖p - q‖)
    (hx : ∀ s t, ‖x s - x t‖ ≤ V * |s - t|) :
    ∀ s t, |H (x s) - H (x t)| ≤ (L * V) * |s - t| := by
  intro s t
  calc |H (x s) - H (x t)| ≤ L * ‖x s - x t‖ := hH _ _
    _ ≤ L * (V * |s - t|) := mul_le_mul_of_nonneg_left (hx s t) hL
    _ = (L * V) * |s - t| := by ring

/-- **Theorem 11 (The inter-sample margin `M Δt / 2` cannot be lowered).**
For `M > 0`, `Δt > 0` and any margin `m < M Δt / 2` there is an `M`-Lipschitz `h` with
`h t₀ ≥ m`, `h (t₀ + Δt) ≥ m` and `h t < 0` at some `t ∈ [t₀, t₀ + Δt]`. -/
theorem intersample_margin_sharp {M Δt t₀ m : ℝ} (hM : 0 < M) (hΔ : 0 < Δt)
    (hm : m < M * Δt / 2) :
    ∃ h : ℝ → ℝ, (∀ a b : ℝ, |h a - h b| ≤ M * |a - b|) ∧ m ≤ h t₀ ∧ m ≤ h (t₀ + Δt) ∧
      ∃ t, t₀ ≤ t ∧ t ≤ t₀ + Δt ∧ h t < 0 := by
  refine ⟨fun t => M * |t - (t₀ + Δt / 2)| - (M * Δt / 2 - m), ?_, ?_, ?_,
    t₀ + Δt / 2, by linarith, by linarith, ?_⟩
  · intro a b
    beta_reduce
    have h1 : |M * |a - (t₀ + Δt / 2)| - (M * Δt / 2 - m)
        - (M * |b - (t₀ + Δt / 2)| - (M * Δt / 2 - m))|
        = M * abs (|a - (t₀ + Δt / 2)| - |b - (t₀ + Δt / 2)|) := by
      rw [show M * |a - (t₀ + Δt / 2)| - (M * Δt / 2 - m)
        - (M * |b - (t₀ + Δt / 2)| - (M * Δt / 2 - m))
        = M * (|a - (t₀ + Δt / 2)| - |b - (t₀ + Δt / 2)|) by ring, abs_mul, abs_of_pos hM]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    calc abs (|a - (t₀ + Δt / 2)| - |b - (t₀ + Δt / 2)|) ≤ |(a - (t₀ + Δt / 2)) - (b - (t₀ + Δt / 2))| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |a - b| := by ring_nf
  · beta_reduce
    rw [show t₀ - (t₀ + Δt / 2) = -(Δt / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  · beta_reduce
    rw [show t₀ + Δt - (t₀ + Δt / 2) = Δt / 2 by ring, abs_of_pos (by linarith)]
    linarith
  · beta_reduce
    simp
    linarith

/-- **Theorem 12 (Sampled-data safety from a discrete-time CBF on the tightened barrier; margin idea as in Breeden, Garg, Panagou 2021, arXiv:2103.03677).**
Let `h : ℝ → ℝ` be `M`-Lipschitz (`M ≥ 0`), sample period `Δt > 0`, `α ∈ [0, 1]`, and let
`g k = h (t₀ + k Δt) - M Δt / 2` satisfy `0 ≤ g 0` and `(1 - α) g k ≤ g (k + 1)`.  Then
`0 ≤ h t` for every real `t ≥ t₀` (not only at sample instants). -/
theorem sampled_data_safe (h : ℝ → ℝ) {t₀ Δt M α : ℝ} (hM : 0 ≤ M) (hΔ : 0 < Δt)
    (hlip : ∀ a b : ℝ, |h a - h b| ≤ M * |a - b|) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hinit : M * Δt / 2 ≤ h t₀)
    (hstep : ∀ k : ℕ, (1 - α) * (h (t₀ + k * Δt) - M * Δt / 2)
        ≤ h (t₀ + (k + 1 : ℕ) * Δt) - M * Δt / 2) :
    ∀ t : ℝ, t₀ ≤ t → 0 ≤ h t := by
  have hg := dcbf_system_invariance (X := ℕ) (U := Unit) (fun k _ => k + 1)
    (fun k => h (t₀ + k * Δt) - M * Δt / 2) hα0 hα1 (fun k => k) (fun _ => ())
    (fun _ => rfl) (fun k => by simpa using hstep k) (by simpa using hinit)
  intro t ht
  set k : ℕ := ⌊(t - t₀) / Δt⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (t - t₀) / Δt := Nat.floor_le (div_nonneg (by linarith) hΔ.le)
  have hk2 : (t - t₀) / Δt < k + 1 := Nat.lt_floor_add_one _
  have hk1' : t₀ + k * Δt ≤ t := by
    have := (le_div_iff₀ hΔ).mp hk1; linarith
  have hk2' : t ≤ t₀ + k * Δt + Δt := by
    have := (div_lt_iff₀ hΔ).mp hk2; linarith
  have hL := (hg k).2
  have hR := (hg (k + 1)).2
  simp only [Nat.cast_add, Nat.cast_one] at hL hR
  have e : t₀ + k * Δt + Δt = t₀ + ((k : ℝ) + 1) * Δt := by ring
  exact intersample_safety_gap h hM hlip (t₀ := t₀ + k * Δt) (Δt := Δt)
    (by linarith) (by rw [e]; linarith) t hk1' hk2'

/-- The closed-form CBF-QP filter. -/
noncomputable def qpFilter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a uNom : E) (b : ℝ) : E :=
  if 0 ≤ @inner ℝ E _ a uNom + b then uNom
  else uNom - ((@inner ℝ E _ a uNom + b) / ‖a‖ ^ 2) • a

/-- **Theorem 13 (The filter is the unique minimizer).** For `a ≠ 0`: `qpFilter a uNom b` is
feasible, every feasible `u` has `‖qpFilter - uNom‖² + ‖u - qpFilter‖² ≤ ‖u - uNom‖²`, and any
feasible `u` that is at least as close to `uNom` equals `qpFilter a uNom b`. -/
theorem qp_filter_unique_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a uNom : E) (ha : 0 < ‖a‖ ^ 2) (b : ℝ) :
    0 ≤ @inner ℝ E _ a (qpFilter a uNom b) + b ∧
    (∀ u : E, 0 ≤ @inner ℝ E _ a u + b →
      ‖qpFilter a uNom b - uNom‖ ^ 2 + ‖u - qpFilter a uNom b‖ ^ 2 ≤ ‖u - uNom‖ ^ 2) ∧
    (∀ u : E, 0 ≤ @inner ℝ E _ a u + b → ‖u - uNom‖ ≤ ‖qpFilter a uNom b - uNom‖ →
      u = qpFilter a uNom b) := by
  have H := cbf_qp_min_norm_filter a uNom ha b
  have H1 : 0 ≤ @inner ℝ E _ a (qpFilter a uNom b) + b := H.1
  have H2 : ∀ u : E, 0 ≤ @inner ℝ E _ a u + b →
      ‖qpFilter a uNom b - uNom‖ ^ 2 + ‖u - qpFilter a uNom b‖ ^ 2 ≤ ‖u - uNom‖ ^ 2 := H.2
  refine ⟨H1, H2, fun u hu hle => ?_⟩
  have h1 := H2 u hu
  have h2 : ‖u - uNom‖ ^ 2 ≤ ‖qpFilter a uNom b - uNom‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h3 : ‖u - qpFilter a uNom b‖ ^ 2 ≤ 0 := by linarith
  have h4 : ‖u - qpFilter a uNom b‖ ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))

/-- **Theorem 14 (Optimal value: distance to the half-space).**
`‖qpFilter a uNom b - uNom‖² = (max 0 (-(⟨a, uNom⟩ + b)))² / ‖a‖²`. -/
theorem qp_filter_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a uNom : E) (b : ℝ) :
    ‖qpFilter a uNom b - uNom‖ ^ 2
      = (max 0 (-(@inner ℝ E _ a uNom + b))) ^ 2 / ‖a‖ ^ 2 := by
  unfold qpFilter
  by_cases hg : 0 ≤ @inner ℝ E _ a uNom + b
  · simp only [hg, ↓reduceIte, max_eq_left (by linarith : -(@inner ℝ E _ a uNom + b) ≤ 0)]; simp
  · simp only [hg, ↓reduceIte]
    push Not at hg
    rw [max_eq_right (by linarith), sub_sub_cancel_left, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, neg_sq]
    field_simp

/-- If `a = 0` the constraint is `0 ≤ b`: infeasible for `b < 0`, so nonzero `a` is a genuine
hypothesis of Theorems 4 and 13 (Theorem 14 holds without it). -/
theorem qp_zero_normal_infeasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) {b : ℝ} (hb : b < 0) : ¬ (0 ≤ @inner ℝ E _ (0 : E) u + b) := by
  simp; linarith

private lemma relu_aux (s t : ℝ) :
    (max 0 (-s) - max 0 (-t)) * (s - t) ≤ -(max 0 (-s) - max 0 (-t)) ^ 2 := by
  rcases le_total 0 (-s) with h1 | h1 <;> rcases le_total 0 (-t) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; nlinarith
  · rw [max_eq_right h1, max_eq_left h2]; nlinarith
  · rw [max_eq_left h1, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1, max_eq_left h2]; nlinarith

private lemma qpFilter_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a uNom : E) (b : ℝ) :
    qpFilter a uNom b
      = uNom + (max 0 (-(@inner ℝ E _ a uNom + b)) / ‖a‖ ^ 2) • a := by
  unfold qpFilter
  by_cases hg : 0 ≤ @inner ℝ E _ a uNom + b
  · simp only [hg, ↓reduceIte, max_eq_left (by linarith : -(@inner ℝ E _ a uNom + b) ≤ 0)]; simp
  · simp only [hg, ↓reduceIte]
    push Not at hg
    rw [max_eq_right (by linarith), sub_eq_add_neg, ← neg_smul, ← neg_div]

/-- **Theorem 15 (The safety filter is nonexpansive in the nominal input).**
For fixed `a ≠ 0`, `b`: `‖qpFilter a x b - qpFilter a y b‖ ≤ ‖x - y‖`.  It is the metric
projection onto a half-space, so this is the nonexpansiveness of metric projections onto closed
convex sets in Hilbert space (a convex-analysis textbook fact). It is a different property from
the Lipschitz continuity of the state feedback proved in Ames et al. 2017. -/
theorem qp_filter_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (ha : 0 < ‖a‖ ^ 2) (b : ℝ) (x y : E) :
    ‖qpFilter a x b - qpFilter a y b‖ ≤ ‖x - y‖ := by
  rw [qpFilter_eq, qpFilter_eq]
  set n : ℝ := ‖a‖ ^ 2 with hn
  set φx : ℝ := max 0 (-(@inner ℝ E _ a x + b))
  set φy : ℝ := max 0 (-(@inner ℝ E _ a y + b))
  set c : ℝ := (φx - φy) / n with hc
  have hdiff : x + (φx / n) • a - (y + (φy / n) • a) = (x - y) + c • a := by
    rw [hc, sub_div, sub_smul]; abel
  have hcn : c * n = φx - φy := by rw [hc]; field_simp
  have hkey := relu_aux (@inner ℝ E _ a x + b) (@inner ℝ E _ a y + b)
  have hin : @inner ℝ E _ (x - y) a = (@inner ℝ E _ a x + b) - (@inner ℝ E _ a y + b) := by
    rw [real_inner_comm, inner_sub_right]; ring
  have hsq : ‖(x - y) + c • a‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * (c * ((@inner ℝ E _ a x + b)
      - (@inner ℝ E _ a y + b))) + c ^ 2 * n := by
    rw [norm_add_sq_real, inner_smul_right, hin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hk2 : c * ((@inner ℝ E _ a x + b) - (@inner ℝ E _ a y + b)) ≤ -(c ^ 2 * n) := by
    by_contra hcon
    push Not at hcon
    have h1 := mul_lt_mul_of_pos_left hcon ha
    rw [← hcn] at hkey
    nlinarith [h1, hkey]
  rw [hdiff]
  have hle : ‖(x - y) + c • a‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsq]; nlinarith [mul_nonneg (sq_nonneg c) ha.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle

/-- **Theorem 16 (Closed-loop safety with the QP filter).**
Let `h (k + 1) = ⟨a k, u k⟩ + c k` (the next barrier value is affine in the input) with `a k ≠ 0`,
`α ∈ [0, 1]`, `0 ≤ h 0`, and let `u k = qpFilter (a k) (unom k) (c k - (1 - α) * h k)` (the QP
for the constraint `h (k+1) ≥ (1 - α) h k`).  Then `(1 - α)^k h 0 ≤ h k` and `0 ≤ h k` for all
`k`, whatever the nominal inputs `unom k`. -/
theorem filtered_closed_loop_safe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (h : ℕ → ℝ) (a unom u : ℕ → E) (c : ℕ → ℝ)
    (ha : ∀ k, 0 < ‖a k‖ ^ 2)
    (hh : ∀ k, h (k + 1) = @inner ℝ E _ (a k) (u k) + c k)
    (hu : ∀ k, u k = qpFilter (a k) (unom k) (c k - (1 - α) * h k)) (h0 : 0 ≤ h 0) :
    ∀ k : ℕ, (1 - α) ^ k * h 0 ≤ h k ∧ 0 ≤ h k := by
  refine discrete_cbf_invariance.1 h α hα0 hα1 h0 (fun k => ?_)
  have hf := (qp_filter_unique_minimizer (a k) (unom k) (ha k) (c k - (1 - α) * h k)).1
  rw [← hu k] at hf
  rw [hh k]
  linarith

end Formal.Geometry.GeofenceCBF
