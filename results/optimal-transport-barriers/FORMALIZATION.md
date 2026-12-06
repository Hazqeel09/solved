# Formalization notes: `optimal-transport-barriers`

- **Modules:** [`formal/Formal/Physics/OptTransport.lean`](../../formal/Formal/Physics/OptTransport.lean) (namespace `Formal.Physics.OptTransport`) and the new [`formal/Formal/Physics/OptTransportDuality.lean`](../../formal/Formal/Physics/OptTransportDuality.lean) (namespace `Formal.Physics.OptTransportDuality`, imports the former).
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Physics.OptTransport.kantorovich_weak_duality` | For `π ≥ 0` with row sums `a`, column sums `b` and `u i + v j ≤ C i j`: dual value `≤ ∑ π C`; equality iff `∀ i j, 0 < π i j → u i + v j = C i j`. |
| 1 | `Formal.Physics.OptTransportDuality.weak_duality` | The inequality, for `IsCoupling a b π` and `DualFeasible C u v`. |
| 2 | `Formal.Physics.OptTransportDuality.kantorovich_strong_duality` | `a, b ≥ 0`, `∑ a = ∑ b`, any `C`: `∃ πs`, coupling, minimal cost among all couplings, and `∀ ε > 0, ∃ u v`, feasible with `cost πs - ε < dual value`. |
| 2 | `Formal.Physics.OptTransportDuality.exists_optimal_coupling` | Same hypotheses: a coupling of minimal cost exists. |
| 2 | `Formal.Physics.OptTransportDuality.kantorovich_strong_duality_isLUB` | Same hypotheses: `∃ πs`, coupling, minimal cost, with `IsLUB {dualVal a b u v | DualFeasible C u v} (cost C πs)`. |
| 3 | `Formal.Physics.OptTransport.sinkhorn_entropic_sandwich` | Positive probability marginals, coupling `π`, `ε ≥ 0`: `0 ≤ I(π) ≤ min (H a) (H b)` and the two-sided bound on `⟨C,π⟩ + ε I(π)`. |
| 4(a) | `Formal.Physics.OptTransportDuality.vUpdate_col_marginal`, `uUpdate_row_marginal` | Positive `u` (resp. `v`) and `0 < m` (resp. `0 < n`): column (resp. row) marginals of `scalePlan` equal `b` (resp. `a`) after the half-step. |
| 4(b) | `Formal.Physics.OptTransportDuality.sinkhorn_fixed_point_optimal` | `a, b > 0`, `ε > 0`, positive `u, v` with `v = vUpdate u`, `u = uUpdate v`: `scalePlan` is a coupling, has the Gibbs form with `α = ε log (u/a)`, `β = ε log (v/b)`, and for every coupling `π` (with `entropicObj` = `F_ε`): `F_ε π - F_ε P = ε · klDiv π P` and `F_ε P ≤ F_ε π`. |
| 4 | `Formal.Physics.OptTransport.sinkhorn_gibbs_optimality` | For `πStar` *assumed* of Gibbs form and feasible: `F π - F πStar = ε klDiv π πStar ∧ F πStar ≤ F π`. |
| 5 | `Formal.Physics.OptTransport.wasserstein_tv_sandwich` | Lower bound for every coupling and, if `TV > 0`, upper bound for the maximal-overlap coupling (hypotheses as in PROOF.md). |
| 6 | `Formal.Physics.OptTransport.score_mode_blindness` | For `w, w' ∈ (0,1)`, any `μ`, `x`, with `s_w` defined by its closed form: the difference identity and the pointwise envelope. |

Supporting: `IsCoupling`, `cost`, `dualVal`, `DualFeasible`, `Tmap`, `coneImage`, `isCompact_coupling`, `isClosed_coneImage`, `convex_coneImage`, `exists_coupling`, `entropicObj`, `gibbsK`, `scalePlan`, `vUpdate`, `uUpdate`.

## Modelling assumptions taken as hypotheses

- `sinkhorn_gibbs_optimality` assumes the plan has Gibbs form; `sinkhorn_fixed_point_optimal` assumes a fixed point `(u, v)` of both half-steps exists.
- `score_mode_blindness` takes the closed-form score as a definition.

## Not formalized

- Dual attainment (existence of optimal `(u, v)`); existence and convergence of Sinkhorn iterations; uniqueness of the entropic minimiser; the integration of the Fisher envelope over `ℝ`; identification of the closed-form score with the derivative of `log p_w`; the value-level (infimum) form of the entropic sandwich; Kantorovich–Rubinstein duality.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: `formal/FormalTests/Axioms.lean` (generated; the new module must be added to `formal/Formal.lean` by the integrator).
