# Statement correspondence: `funnel-docking-capture-barriers`

Module: [FunnelDocking.lean](../../formal/Formal/Geometry/FunnelDocking.lean). Namespace: `Formal.Geometry.FunnelDocking`. Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Geometry.FunnelDocking.friction_jamming_wall` | `g, μ > 0`, `0 < β < π/2`: `0 < g(cos β − μ sin β) ↔ tan β < 1/μ` and `g(cos β − μ sin β) ≤ 0 ↔ 1/μ ≤ tan β`. |
| 2 | `Formal.Geometry.FunnelDocking.ballistic_rim_capture` | `g > 0`, `0 ≤ h_d ≤ h_d'`, `v_z, v_r ≥ 0`: `0 ≤ t_fall`, `g t²/2 + v_z t = h_d`, `t_fall ≤ t_fall'`, `e_r + v_r t_fall ≤ e_r + v_r t_fall'`. |
| 3 | `Formal.Geometry.FunnelDocking.inelastic_bounce_ceil` | `0 ≤ e < 1`, `g > 0`: `e² E₀ < H_f ↔ e²(2 g h_d + v₀²) < 2 g H_f` and `0 < E₀ → e² E₀ < E₀`, `E₀ = h_d + v₀²/(2g)`. |
| 4 | `Formal.Geometry.FunnelDocking.magnetic_pull_in_rad` | `d₀, F_fric > 0`: `F_fric < C_m/(r² + d₀²) ↔ r² < C_m/F_fric − d₀²`. |
| 5 | `Formal.Geometry.FunnelDocking.funnel_depth_tradeoff` | `R_eff, μ > 0`, `0 < β < π/2`, `tan β < 1/μ` ⟹ `μ R_eff < R_eff/tan β`. |
| 6 | `Formal.Geometry.FunnelDocking.reaches_throat_iff` | `0 ≤ v₀`, `0 < L`: `ReachesThroat v₀ a L ↔ (0 < v₀ ∨ 0 < a) ∧ 0 ≤ v₀² + 2 a L`. |
| 7 | `Formal.Geometry.FunnelDocking.funnel_capture_region` | `g, μ > 0`, `0 < β < π/2`, `r_t < r`, `0 ≤ v₀`: `ReachesThroat v₀ (slideAcc g β μ) ((r−r_t)/sin β) ↔ (0 < v₀ ∨ tan β < 1/μ) ∧ 0 ≤ v₀² + 2g(cos β/sin β − μ)(r−r_t)`. |
| 8 | `Formal.Geometry.FunnelDocking.funnel_capture_radius` | `g > 0`, `0 < β < π/2`, `r_t < r`, `0 < v₀`, `cos β/sin β < μ`: `ReachesThroat v₀ (slideAcc g β μ) ((r−r_t)/sin β) ↔ r − r_t ≤ v₀²/(2g(μ − cos β/sin β))`. |

Definitions: `slideAcc g β μ = g(cos β − μ sin β)`; `ReachesThroat v₀ a L = ∃ t, 0 ≤ t ∧ 0 ≤ v₀ + a t ∧ v₀ t + a t²/2 = L`.

## Modelling assumptions taken as hypotheses

* The wall contact model of PROOF.md (point mass, straight wall, constant down-slope acceleration `a = g(cos β − μ sin β)` while sliding, rest when the speed reaches zero and `a ≤ 0`) is encoded in the definition of `ReachesThroat` and `slideAcc`; it is a model, not derived from rigid-body mechanics.
* Results 3 and 4 assume the stated rebound-height and force-law formulas.

## Not formalized

* Arrival speed at the throat (including zero speed on the boundary of the capture region).
* Impact at wall entry, composition of the ballistic phase with the wall phase, rigid-body (non-point-mass) contact, compliance, Whitney's wedging/jamming analysis, three-dimensional funnels.

## Trust

Checked by the Lean kernel; no `sorry`, axiom or `native_decide`. The axiom audit is `formal/FormalTests/Axioms.lean` (generated from the catalogue).
