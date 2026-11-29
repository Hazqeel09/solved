# Formal statement correspondence

All ten theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Biophysics/KineticProofreading.lean`](../../formal/Formal/Biophysics/KineticProofreading.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Reversible 1-stage Hopfield–Ninio steady-state concentrations `(C₀, C₁)`, dimensionless error `η(γ, a; x, y, w)`, and exact floor | `Solved.Biophysics.KPR.kpr1C0`, `kpr1C1`, `kpr1Error`, `kpr1Floor` |
| Theorem 1: exact steady-state master-equation rate balance & dimensionless error reduction | `Solved.Biophysics.KPR.kpr1_steady_state` |
| Theorem 2: detailed-balance rigidity (`η = 1/γ` at `w = 0`, `η > 1/γ` at `w > 0`) | `Solved.Biophysics.KPR.kpr1_equilibrium_identity` |
| Theorem 3: strict monotonicity of proofreading error in catalytic speed `w` | `Solved.Biophysics.KPR.kpr1_speed_monotone` |
| Theorem 4: exact finite-dissipation 1-stage error floor & strict dominance over `1/γ²` and `1/(γ a)` | `Solved.Biophysics.KPR.kpr1_exact_error_floor` |
| Theorem 5: exact sharpness of the 1-stage floor as `x → 0⁺` at `y* = √(a / γ)` | `Solved.Biophysics.KPR.kpr1_floor_sharp` |
| Theorem 6: Hopfield impossibility `η_req > 1/γ²` & exact minimum cycle affinity `F_min` | `Solved.Biophysics.KPR.kpr1_min_affinity` |
| `M`-checkpoint cascade error `η(f)` and total cognate yield `Y(f)` | `Solved.Biophysics.KPR.cascadeError`, `cascadeYield` |
| Theorem 7: exact `M`-checkpoint yield–error Pareto frontier & equal-allocation optimality | `Solved.Biophysics.KPR.kpr_cascade_pareto_frontier` |
| Theorem 8: exact finite-`M` cognate yield ceiling & minimum futile-cycling waste | `Solved.Biophysics.KPR.kpr_yield_waste_bounds` |
| Theorem 9: universal stage-independent yield–error conservation law `η ≥ Y^(γ - 1)` | `Solved.Biophysics.KPR.kpr_universal_yield_error_law` |
| Theorem 10: exact asymptotic attainment of `Y^(γ - 1)` as `M → ∞` | `Solved.Biophysics.KPR.kpr_pareto_tendsto_universal` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Decimal table entries are verified in Python (`solved/kinetic_proofreading.py`). General multicyclic proofreading graphs beyond 1-stage reversible cycles and `M`-checkpoint irreversible cascades sit outside this module's scope.
