# Formalization notes: `rotor-inflow-capture-barriers`

- Module: [`formal/Formal/Physics/RotorInflow.lean`](../../formal/Formal/Physics/RotorInflow.lean), imports `Formal.Physics.BluffDisk` (for `diskDecay`, `hasDerivAt_axisRatio`, `tendsto_axisRatio`).
- Namespace `Formal.Physics.RotorInflow`; Lean 4 / Mathlib as pinned in `formal/lean-toolchain`.

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Physics.RotorInflow.actuator_disc_derivation` | `ρ,A>0`, `0≤Vc`, `0<vi`, `0<w`, mass, momentum and energy equations as hypotheses; conclusion: `w=2vi ∧ vi(vi+Vc)=T/(2ρA) ∧ vi=climbInducedVel Vc √(T/(2ρA)) ∧ Aw(Vc+2vi)=A(Vc+vi) ∧ (Vc=0 → Aw=A/2 ∧ w=2√(T/(2ρA)))` |
| 2 | `Formal.Physics.RotorInflow.actuator_disc_exists` | `ρ,A,T>0`, `0≤Vc`: with `vi=climbInducedVel`, `w=2vi`, `Aw=A(Vc+vi)/(Vc+2vi)`: `0<vi ∧ 0<Aw` and the three equations hold |
| 3 | `Formal.Physics.RotorInflow.climb_root_eq` | `0≤Vc`, `0<vi`, `vi(vi+Vc)=vh²` implies `vi = climbInducedVel Vc vh` |
| 4 | `Formal.Physics.RotorInflow.capture_radius_from_streamtube` | `R,rc,Vc,vi>0`, `vi(vi+Vc)=vh²`, `rc²Vc=R²(Vc+vi)` implies `R<rc ∧ rc²/R²=(1+√(1+4(vh/Vc)²))/2` |
| 4 | `Formal.Physics.RotorInflow.capture_radius_from_actuator_disc` | disc equations with `A=πR²`, `Vc>0`, and `π rc² Vc=πR²(Vc+vi)` imply the same conclusion with `vh=√(T/(2ρπR²))` |
| 5 | `Formal.Physics.RotorInflow.actuator_disc_momentum` | closed-form properties of `climbInducedVel` for `Vc>0` (`0<vi<vh<vi+Vc`, quadratic, `2ρA vh²=T`) |
| 5 | `Formal.Physics.RotorInflow.upward_suction_magnify` | `R<rcap`, `rcap²/R²` formula, strictly decreasing in `V` for the expression `R√(1+vi(V)/V)` |
| 6 | `Formal.Physics.RotorInflow.stokes_ode_unique` | real normed space, `HasDerivAt` at every `t : ℝ` (solutions defined only on `[0,∞)` are not covered), `v'=(1/τ)•(g-v)` for two functions, equal at 0, implies equal everywhere (no sign condition on `τ` needed) |
| 6 | `Formal.Physics.RotorInflow.stokes_const_flow_solution` | the explicit function solves the ODE and equals `v₀` at 0 |
| 6 | `Formal.Physics.RotorInflow.stokes_relaxation_envelope` | any solution (`τ>0`, `t≥0`) equals the explicit formula; norm identity and bound |
| 6 | `Formal.Physics.RotorInflow.stokes_displacement` | solutions `v`, `x'=v` give the displacement formula for all `t`, and norm identity and bound for `t≥0` |
| 7 | `Formal.Physics.RotorInflow.stokes_ramp_lag` | scalar ramp: slip formula for all solutions; for `v 0 = u0`, `0≤a`: slip formula, `|slip|≤aτ` for `t≥0`, limit `-(aτ)` |
| 8 | `Formal.Physics.RotorInflow.stokes_radial_deflection` | scalar, `v0=0=x0`, `T>0`: `x T = ur(T-τ(1-e^{-T/τ}))`, `0<x T<ur T` |
| 9 | `Formal.Physics.RotorInflow.vortex_cylinder_axis_integral` | `R>0`, any real `z`: improper integral over `Ioi 0` equals `1+z/√(R²+z²)` |
| 10 | `Formal.Physics.RotorInflow.vortex_cylinder_half_rule` | `R>0`, `γ=2vi`: `W` equals `γ/2` times the integral, `W 0 = vi`, `W → 2vi`, `W(-h)=vi·diskDecay R h` |
| 11 | `Formal.Physics.RotorInflow.sphere_streamline_displacement` | stream-function equality hypothesis, `0<a<r`, `ρ,U>0`: `ρ₀<ρ`, `U(1-a³/r³)<U` |

## Modelling assumptions taken as hypotheses

- Mass, momentum and energy conservation of the one-dimensional actuator disc (M1), as equations in `actuator_disc_derivation`, `actuator_disc_exists`'s conclusion and `capture_radius_from_actuator_disc`.
- Streamtube mass balance (M2) in the capture-radius theorems.
- The Stokes ODE (M3) as `HasDerivAt` hypotheses.
- The ring Biot–Savart kernel (M4): the kernel `R²/√(R²+s²)³` is written into the integrand; its derivation is not formalized.
- The sphere stream function (M5): hypothesis `hpsi` in `sphere_streamline_displacement`.

## Not formalized

- Biot–Savart law for a ring and the vortex-cylinder model's validity; sphere stream function.
- Uniqueness of the actuator-disc state beyond the positive-root statement (descent states are not covered).
- Particle capture criteria; nonlinear or history drag.
- The textbook references (Rankine–Froude, Leishman) are cited only.

## Trust

Kernel-checked. Declared axioms are audited by the generated `formal/FormalTests/Axioms.lean`; the module adds no axioms and uses no `sorry`.
