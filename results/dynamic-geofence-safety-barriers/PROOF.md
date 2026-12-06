# Discrete-time control barrier functions, standoff kinematics, sampling margin, and the CBF-QP half-space filter

Motivation only: the vocabulary (geofence, standoff radius, agent, obstacle) comes from collision avoidance for a vehicle near a moving exclusion zone. Nothing here is an operational, safety-certification or performance claim; every result is a statement about the stated mathematical models.

## Setting

All quantities are real. Assumptions that are **modelling choices** (not derived) are marked (M).

* **Discrete-time CBF condition.** A system `x(k+1) = f(x(k), u(k))`, a function `h`, and `α ∈ [0,1]`. The condition is `h(f(x,u)) ≥ (1-α) h(x)` (Agrawal and Sreenath 2017).
* **Scalar integrator** (M): `x⁺ = x + u`, `h(x) = x`, safe set `{x ≥ 0}`.
* **Standoff model** (M): a 1-D agent approaches an obstacle at initial gap `d`. It moves at speed `v_p ≥ 0` for the reaction time `τ ≥ 0`, then brakes with constant deceleration `a = γ a_b` (`a_b > 0`, `γ > 0`) until rest at `T = τ + v_p/a`. Its position is `agentPos`. The obstacle's advance toward the agent satisfies `x_h(t) ≤ v_h t + ε` on `[0,T]` (`v_h ≥ 0`; `ε` stands for localization error). Clearance is `d − agentPos(t) − x_h(t)`.
* **Sampling model** (M): `h : ℝ → ℝ` is `M`-Lipschitz, samples at `t₀ + kΔt`, `Δt > 0`.
* **QP model**: in a real inner-product space `E`, minimise `‖u − u_nom‖` over `{u : ⟨a,u⟩ + b ≥ 0}`, `a ≠ 0`; `qpFilter` is the closed form (`u_nom` if `g := ⟨a,u_nom⟩+b ≥ 0`, else `u_nom − (g/‖a‖²) a`).
* **Closed-loop model** (M): the next barrier value is affine in the input, `h(k+1) = ⟨a_k,u_k⟩ + c_k`, and the QP constraint is the CBF condition.

## Results

Names are in namespace `Formal.Geometry.GeofenceCBF`.

**Elementary supporting lemmas (algebra, kept from the earlier version).**

1. `min_standoff_radius_exact` (arithmetic): with `R = standoffRadius = v_p²/(2γa_b) + v_p τ + v_h(τ + v_p/(γ a_b)) + ε`, if `d ≥ R` and `d_h ≤ v_h(τ+v_p/(γa_b))+ε` then `d − d_p − d_h ≥ 0`; if `d < R` the clearance against the maximal advance is negative; for `v_p > 0`, `0 < γ₁ < γ₂` gives `R(γ₂) < R(γ₁)`. The "sharpness" here is arithmetic given the definition of `R`; the kinematic statement is Result 9.
2. `discrete_cbf_invariance` (Agrawal and Sreenath 2017, elementary induction): for `α ∈ [0,1]`, `h 0 ≥ 0`, `h(k+1) − h(k) ≥ −α h(k)` for all `k`: `(1−α)^k h 0 ≤ h k` and `0 ≤ h k`; and for `α > 1`, `h0 > 0` the equality sequence has `h 1 < 0`.
3. `intersample_safety_gap` (cf. Breeden, Garg and Panagou 2021, arXiv:2103.03677): if `h` is `M`-Lipschitz (`M ≥ 0`) and `h(t₀), h(t₀+Δt) ≥ MΔt/2` then `h(t) ≥ 0` for all `t ∈ [t₀, t₀+Δt]`.
4. `cbf_qp_min_norm_filter` (half-space projection; CBF-QP closed form as in Ames et al. 2017): `qpFilter` is feasible and, for every feasible `u`, `‖u*−u_nom‖² + ‖u−u*‖² ≤ ‖u−u_nom‖²`.
5. `minkowski_hull_margin` (triangle inequality): `‖ĉ−c‖ ≤ ε` and `r_obs + r_agent + ε ≤ ‖p−ĉ‖` imply `r_obs + r_agent ≤ ‖p−c‖`.

**System-level results.**

6. `dcbf_system_invariance` (Agrawal and Sreenath 2017 condition): for any `f, h, x, u` with `x(k+1) = f(x k)(u k)`, `α ∈ [0,1]`, `(1−α)h(x k) ≤ h(f (x k)(u k))` for all `k` and `h(x 0) ≥ 0`: `(1−α)^k h(x 0) ≤ h(x k)` and `h(x k) ≥ 0` for all `k`.
7. `dcbf_bound_attained`: for every real `α, h0` there is a trajectory (the system `x ↦ (1−α)x`) with `x 0 = h0`, equality in the CBF condition at every step, and `x k = (1−α)^k h0`. So the bound in Result 6 cannot be improved.
8. `integrator_cbf_threshold` (standard observation, stated as an iff): for the scalar integrator, `(∀ x u, 0 ≤ x → (1−α)x ≤ x+u → 0 ≤ x+u) ↔ α ≤ 1`. (Remark, proved in Lean only for the witness `x = 1`, `u = −α`: for `α > 1` the admissible input `u = −αx` leaves the safe set from every `x > 0`.)
9. `standoff_horizon_safe_iff` (kinematic derivation of the standoff radius): under the standoff model, `(∀ obstacle motions x_h with x_h(t) ≤ v_h t + ε on [0,T], ∀ t ∈ [0,T], clearance ≥ 0) ↔ standoffRadius v_p v_h a_b γ τ ε ≤ d`. Supporting: `agentPos_stop` (`agentPos(T) = v_pτ + v_p²/(2a)`) and `agentPos_le_stop` (`agentPos(t) ≤ v_pτ + v_p²/(2a)` for all `t`).
10. `lipschitz_comp_traj` (chain rule for Lipschitz constants; elementary): if `H` is `L`-Lipschitz and `‖x(s) − x(t)‖ ≤ V|s−t|` then `H∘x` is `LV`-Lipschitz. This derives the constant `M = LV` used in Result 3.
11. `intersample_margin_sharp` (sharpness of a margin of Breeden et al. 2021 type): for `M, Δt > 0` and every `m < MΔt/2` there is an `M`-Lipschitz `h` with `h(t₀) ≥ m`, `h(t₀+Δt) ≥ m` and `h(t) < 0` for some `t ∈ [t₀,t₀+Δt]` (so the margin `MΔt/2` in Result 3 cannot be lowered; at `m = MΔt/2` the tent `M|t − mid|` touches zero).
12. `sampled_data_safe` (tightened-barrier argument of the type in Breeden, Garg and Panagou 2021, arXiv:2103.03677): if `h` is `M`-Lipschitz, `α ∈ [0,1]`, `h(t₀) ≥ MΔt/2`, and `g_k = h(t₀+kΔt) − MΔt/2` satisfies `(1−α) g_k ≤ g_{k+1}`, then `h(t) ≥ 0` for every real `t ≥ t₀`.
13. `qp_filter_unique_minimizer` (`‖a‖² > 0`; half-space projection, CBF-QP closed form as in Ames et al. 2017): `qpFilter` is feasible, satisfies the Pythagorean inequality (Result 4), and every feasible `u` with `‖u−u_nom‖ ≤ ‖qpFilter−u_nom‖` equals `qpFilter`. So it is the unique minimiser. Also `qp_zero_normal_infeasible`: for `a = 0`, `b < 0` no input is feasible, so `a ≠ 0` cannot be dropped.
14. `qp_filter_value` (distance to a half-space; elementary): `‖qpFilter − u_nom‖² = (max 0 (−g))² / ‖a‖²` (squared distance to the half-space).
15. `qp_filter_nonexpansive` (`‖a‖² > 0`): `‖qpFilter a x b − qpFilter a y b‖ ≤ ‖x − y‖`. This is nonexpansiveness of the metric projection onto a closed convex set in Hilbert space (convex-analysis textbook fact), a different property from the Lipschitz continuity of the state feedback proved in Ames et al. 2017.
16. `filtered_closed_loop_safe` (composition of Results 2 and 13, with the discrete CBF condition of Agrawal and Sreenath 2017): in the closed-loop model with `a_k ≠ 0`, `α ∈ [0,1]`, `h 0 ≥ 0` and `u_k = qpFilter a_k u_nom,k (c_k − (1−α) h_k)` for arbitrary nominal inputs: `(1−α)^k h 0 ≤ h k` and `h k ≥ 0` for all `k`.

## Proofs

*Result 2/6.* Induction: `h(k+1) ≥ (1−α)h(k) ≥ (1−α)(1−α)^k h(0)` using `1−α ≥ 0`; nonnegativity from `(1−α)^k h(0) ≥ 0`. For `α > 1`, `h(k) = (1−α)^k h0` gives `h(1) = (1−α)h0 < 0`. Result 6 applies this to `k ↦ h(x k)`.

*Result 7.* Direct: `(1−α)^{k+1} h0 = (1−α)·(1−α)^k h0`.

*Result 8.* (⇐) `x + u ≥ (1−α)x ≥ 0` when `α ≤ 1`, `x ≥ 0`. (⇒) if `α > 1`, take `x = 1`, `u = −α`: the condition `1−α ≤ 1−α` holds and `x+u = 1−α < 0`.

*Result 9.* Let `a = γ a_b`. For `t ≤ τ`, `D − agentPos(t) = v_p(τ−t) + v_p²/(2a) ≥ 0` with `D = v_pτ + v_p²/(2a)`. For `t > τ`, with `s = t−τ`, `D − agentPos(t) = v_p²/(2a) − v_p s + a s²/2 = (a/2)(v_p/a − s)² ≥ 0`. At `t = T`, `s = v_p/a` gives equality (`agentPos_stop`). (⇐) For `t ≤ T`, clearance `≥ d − D − v_h t − ε ≥ d − D − v_h T − ε = d − R ≥ 0`, using `v_h t ≤ v_h T` and `R = D + v_h T + ε`. (⇒) Choose `x_h(t) = v_h t + ε`; at `t = T` the clearance equals `d − R`, which must be `≥ 0`.

*Result 10.* `|H(x s) − H(x t)| ≤ L‖x s − x t‖ ≤ L V |s−t|`.

*Result 3.* If `t ≤ t₀+Δt/2`, then `|t−t₀| ≤ Δt/2` so `h(t) ≥ h(t₀) − M|t−t₀| ≥ MΔt/2 − MΔt/2 = 0`; symmetric with `t₀+Δt` otherwise.

*Result 11.* Take `h(t) = M|t − (t₀+Δt/2)| − (MΔt/2 − m)`. It is `M`-Lipschitz by the reverse triangle inequality, equals `m` at both endpoints, and at the midpoint equals `m − MΔt/2 < 0`.

*Result 12.* (Margin tightening as in Breeden et al.) Apply Result 6 (with `X = ℕ`, `h(k) = g_k`) to get `g_k ≥ 0`, i.e. every sample is `≥ MΔt/2`. For `t ≥ t₀` let `k = ⌊(t−t₀)/Δt⌋`; then `t ∈ [t₀+kΔt, t₀+(k+1)Δt]` and Result 3 on this interval gives `h(t) ≥ 0`.

*Result 4/13.* If `g ≥ 0` the filter is `u_nom`, and the inequality is `‖u−u_nom‖² ≥ ‖u−u_nom‖²`. If `g < 0`, `u* = u_nom − (g/‖a‖²)a` has `⟨a,u*⟩ + b = 0`. Write `u−u_nom = (u−u*) + (u*−u_nom)`; the cross term is `⟨u−u*, −(g/‖a‖²)a⟩ = (−g/‖a‖²)(⟨a,u⟩ − ⟨a,u*⟩) ≥ 0` since `−g > 0` and `⟨a,u⟩ + b ≥ 0 = ⟨a,u*⟩ + b`. Uniqueness: if `u` is feasible and `‖u−u_nom‖ ≤ ‖u*−u_nom‖` then `‖u−u*‖² ≤ ‖u−u_nom‖² − ‖u*−u_nom‖² ≤ 0`. Zero normal: `⟨0,u⟩ + b = b < 0`.

*Result 14.* If `g ≥ 0` both sides are 0. If `g < 0`, `‖(g/‖a‖²)a‖² = g²/‖a‖²`.

*Result 15.* Write `qpFilter a x b = x + (φ(x)/‖a‖²) a` with `φ(x) = max(0, −(⟨a,x⟩+b))`. With `n = ‖a‖²`, `c = (φ(x)−φ(y))/n`, `‖(x−y) + c a‖² = ‖x−y‖² + 2c(t_x − t_y) + c²n`, where `t_x = ⟨a,x⟩ + b`. The scalar fact `(φ_x−φ_y)(t_x−t_y) ≤ −(φ_x−φ_y)²` (four cases of the two maxima) gives `c(t_x−t_y) ≤ −c²n`, so the squared norm is `≤ ‖x−y‖² − c²n ≤ ‖x−y‖²`.

*Result 16.* The filter's feasibility (Result 13) for the constraint `⟨a_k,u⟩ + c_k − (1−α)h_k ≥ 0` gives `h(k+1) ≥ (1−α)h(k)`; apply Result 2.

*Result 1/5.* Algebra and the triangle inequality, respectively.

## Novelty and prior work

Status: **known**. The entry is a formalization and re-derivation of standard facts, with the system-level statements stated as precisely as Lean allows.

* Forward invariance under the discrete-time CBF condition: Agrawal and Sreenath 2017 (RSS XIII), the condition `Δh ≥ −α h`, `α ∈ (0,1]`.
* CBF-QP as a safety filter, with Lipschitz continuity: Ames, Xu, Grizzle, Tabuada 2017 (IEEE TAC 62(8)); overview in Ames et al. 2019 (ECC, arXiv:1903.11199). The single-constraint QP is the metric projection onto a half-space.
* Sampling margins for continuous-time safety from sampled data: Breeden, Garg and Panagou, "Control Barrier Functions in Sampled-Data Systems" (arXiv:2103.03677), and later work on robust, input-delay and zero-order-hold variants (arXiv:2309.08050, 2005.06418, 2411.17079, 2511.11897). The Lipschitz margin `MΔt/2` and its tightening argument are of the same kind; no claim of priority is made.
* The standoff radius is stopping distance plus obstacle advance; elementary kinematics.

Search record (2026-12-06; no earlier treatment of a *new* claim was needed, so none is made): arXiv API queries for "control barrier functions" with "sampled-data", "inter-sample", "discrete-time" with "tightened"/"counterexample"; web/Crossref verification of the cited works; GitHub repository search "control barrier function lean4" (0 results); grep of the pinned Mathlib for "barrier" (no hit). The search may be incomplete.

## Verification

* Lean: `formal/Formal/Geometry/GeofenceCBF.lean`, checked on the verification pod. Axiom audit generated in `formal/FormalTests/Axioms.lean`.
* Python (`solved/geofence_cbf.py`, `tests/test_geofence_cbf.py`), exact `Fraction` arithmetic:
  * standoff radius against direct evaluation of the clearance on a rational time grid for agent and worst-case obstacle (the minimum falls at the stopping time, so this checks the closed form, not an integration) (clearance minimum is exactly 0 at `d = R`, negative below, positive above), with seeded random parameters;
  * the integrator `α`-threshold against brute-force enumeration of admissible inputs, and the exact worst-case trajectory `(1−α)^k x₀`;
  * `sampled_data_safe`: a concrete M-Lipschitz barrier satisfying its hypotheses, evaluated on a fine rational grid, and the shifted barrier violating safety;
  * the extremal tent barrier (attains margin `MΔt/2`, violated for smaller margins);
  * the QP filter against a grid brute-force minimiser, the Pythagorean inequality at every feasible grid point, nonexpansiveness and idempotence on random instances, and a closed-loop simulation with random `a_k, c_k` and nominal inputs.

## Scope and limitations

* No claim about continuous-time CBFs, relative degree, multiple constraints, input bounds (which can make the QP infeasible), or sensing/model error beyond the explicit `ε` and Lipschitz constant `M`.
* The standoff model is one-dimensional with constant braking; the worst-case obstacle is a single adversarial motion class. It is not a collision-avoidance certificate for any real system.
* Result 12 assumes `h` is `M`-Lipschitz on all of `ℝ`; deriving `M` for a concrete system is Result 10 plus a bound on the trajectory speed, which is not formalized beyond that statement.
* The localization hull (Result 5) is the triangle inequality only.
