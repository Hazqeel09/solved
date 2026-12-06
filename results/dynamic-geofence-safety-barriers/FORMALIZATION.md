# Statement correspondence: `dynamic-geofence-safety-barriers`

Module: [GeofenceCBF.lean](../../formal/Formal/Geometry/GeofenceCBF.lean). Namespace: `Formal.Geometry.GeofenceCBF`. Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Geometry.GeofenceCBF.min_standoff_radius_exact` | For `v_h ≥ 0`, `a_b > 0`, `0 < γ₁ < γ₂`: with `dp, dhMax, R` as defined, `R ≤ d → dh ≤ dhMax → 0 ≤ d − dp − dh`; `d < R → d − dp − dhMax < 0`; `0 < v_p → R(γ₂) < R(γ₁)`. Arithmetic. |
| 2 | `Formal.Geometry.GeofenceCBF.discrete_cbf_invariance` | (a) `∀ h α, 0 ≤ α ≤ 1 → 0 ≤ h 0 → (∀k, h(k+1) − h k ≥ −α h k) → ∀k, (1−α)^k h 0 ≤ h k ∧ 0 ≤ h k`; (b) `∀ α h0, 1 < α → 0 < h0 → ∃ h, h 0 = h0 ∧ (∀k, h(k+1) − h k = −α h k) ∧ h 1 < 0`. |
| 3 | `Formal.Geometry.GeofenceCBF.intersample_safety_gap` | `M ≥ 0`, `∀ a b, |h a − h b| ≤ M|a−b|`, `MΔt/2 ≤ h t₀`, `MΔt/2 ≤ h(t₀+Δt)` ⟹ `∀ t ∈ [t₀,t₀+Δt], 0 ≤ h t`. |
| 4 | `Formal.Geometry.GeofenceCBF.cbf_qp_min_norm_filter` | In a real inner-product space, `0 < ‖a‖²`: the closed-form `uStar` satisfies `0 ≤ ⟨a,uStar⟩ + b` and `‖uStar−uNom‖² + ‖u−uStar‖² ≤ ‖u−uNom‖²` for every feasible `u`. |
| 5 | `Formal.Geometry.GeofenceCBF.minkowski_hull_margin` | `‖ĉ−c‖ ≤ ε`, `r_obs + r_agent + ε ≤ ‖p−ĉ‖` ⟹ `r_obs + r_agent ≤ ‖p−c‖`. |
| 6 | `Formal.Geometry.GeofenceCBF.dcbf_system_invariance` | Any `f : X → U → X`, `h : X → ℝ`, `0 ≤ α ≤ 1`, sequences `x, u` with `x(k+1) = f (x k)(u k)`, `(1−α) h(x k) ≤ h(f (x k)(u k))`, `0 ≤ h(x 0)` ⟹ `∀k, (1−α)^k h(x 0) ≤ h(x k) ∧ 0 ≤ h(x k)`. |
| 7 | `Formal.Geometry.GeofenceCBF.dcbf_bound_attained` | `∀ α h0, ∃ x : ℕ → ℝ, x 0 = h0 ∧ (∀k, x(k+1) = (1−α) x k) ∧ ∀k, x k = (1−α)^k h0`. |
| 8 | `Formal.Geometry.GeofenceCBF.integrator_cbf_threshold` | `∀ α, (∀ x u, 0 ≤ x → (1−α)x ≤ x+u → 0 ≤ x+u) ↔ α ≤ 1`. |
| 9 | `Formal.Geometry.GeofenceCBF.standoff_horizon_safe_iff` | `v_p, v_h ≥ 0`, `a_b, γ > 0`, `τ ≥ 0`: `(∀ x_h, (∀ t ∈ [0,T], x_h t ≤ v_h t + ε) → ∀ t ∈ [0,T], 0 ≤ d − agentPos v_p (γ a_b) τ t − x_h t) ↔ standoffRadius v_p v_h a_b γ τ ε ≤ d`, `T = τ + v_p/(γ a_b)`. |
| 9 (support) | `Formal.Geometry.GeofenceCBF.agentPos_stop`, `Formal.Geometry.GeofenceCBF.agentPos_le_stop` | `0 ≤ v_p`, `0 < a`: `agentPos v_p a τ (τ + v_p/a) = v_pτ + v_p²/(2a)`; `agentPos v_p a τ t ≤ v_pτ + v_p²/(2a)` for every `t`. |
| 10 | `Formal.Geometry.GeofenceCBF.lipschitz_comp_traj` | `L ≥ 0`, `H` `L`-Lipschitz on a normed group, trajectory speed bound `V` ⟹ `∀ s t, |H(x s) − H(x t)| ≤ (L V)|s−t|`. |
| 11 | `Formal.Geometry.GeofenceCBF.intersample_margin_sharp` | `M, Δt > 0`, `m < MΔt/2` ⟹ `∃ h`, `M`-Lipschitz, `m ≤ h t₀`, `m ≤ h(t₀+Δt)`, and `∃ t ∈ [t₀,t₀+Δt], h t < 0`. |
| 12 | `Formal.Geometry.GeofenceCBF.sampled_data_safe` | `M ≥ 0`, `Δt > 0`, `h` `M`-Lipschitz, `0 ≤ α ≤ 1`, `MΔt/2 ≤ h t₀`, `∀k, (1−α)(h(t₀+kΔt) − MΔt/2) ≤ h(t₀+(k+1)Δt) − MΔt/2` ⟹ `∀ t ≥ t₀, 0 ≤ h t`. |
| 13 | `Formal.Geometry.GeofenceCBF.qp_filter_unique_minimizer` | `0 < ‖a‖²`: feasibility, Pythagorean inequality, and `u` feasible with `‖u−uNom‖ ≤ ‖qpFilter−uNom‖` ⟹ `u = qpFilter a uNom b`. |
| 13 (support) | `Formal.Geometry.GeofenceCBF.qp_zero_normal_infeasible` | `b < 0` ⟹ no `u` satisfies `0 ≤ ⟨0,u⟩ + b`. |
| 14 | `Formal.Geometry.GeofenceCBF.qp_filter_value` | `‖qpFilter a uNom b − uNom‖² = (max 0 (−(⟨a,uNom⟩+b)))² / ‖a‖²` (no hypothesis on `a`). |
| 15 | `Formal.Geometry.GeofenceCBF.qp_filter_nonexpansive` | `0 < ‖a‖²` ⟹ `‖qpFilter a x b − qpFilter a y b‖ ≤ ‖x−y‖`. |
| 16 | `Formal.Geometry.GeofenceCBF.filtered_closed_loop_safe` | `0 ≤ α ≤ 1`, `0 < ‖a k‖²`, `h(k+1) = ⟨a k,u k⟩ + c k`, `u k = qpFilter (a k)(unom k)(c k − (1−α) h k)`, `0 ≤ h 0` ⟹ `∀k, (1−α)^k h 0 ≤ h k ∧ 0 ≤ h k`. |

## Modelling assumptions taken as hypotheses

* In Result 9 the obstacle's advance bound `x_h(t) ≤ v_h t + ε` and the agent's reaction/constant-deceleration profile are the model.
* In Result 12 `h` is globally `M`-Lipschitz; in Result 16 the next barrier value is affine in the input.
* Results 2, 6, 12, 16 take the CBF inequality as the hypothesis; the conclusion is invariance, which is the standard theorem, not the hypothesis.

## Not formalized

* Continuous-time CBFs, relative degree, multiple or bounded-input constraints, robust CBFs.
* Deriving `M` or `V` for a concrete dynamical system (only the composition Result 10).
* The literature results cited as context (Ames 2017 Lipschitz theorem in general; Breeden et al. 2021) are not formalized; Result 15 is nonexpansiveness of a half-space projection, a different property.

## Trust

Checked by the Lean kernel; no `sorry`, axiom or `native_decide`. The axiom audit is `formal/FormalTests/Axioms.lean` (generated from the catalogue).
