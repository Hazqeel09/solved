# Formalization notes: `assignment-occlusion-barriers`

Module: [`formal/Formal/Stats/AssignOcclusion.lean`](../../formal/Formal/Stats/AssignOcclusion.lean). Namespace `Formal.Stats.AssignOcclusion`. Lean 4.34.1 with Mathlib (imports `Mathlib.Analysis.Convex.Birkhoff`). Status: `complete` (every result R1 to R9 has a Lean theorem; strong duality and Gaussian tail are explicitly out of scope in PROOF.md).

| PROOF.md result | Lean theorem | Content |
| --- | --- | --- |
| R1 | `Formal.Stats.AssignOcclusion.hungarian_zero_swap` | inner product space, `r≥0`, `‖z_i−x_i‖≤r`: strict dominance if `2r<‖x₁−x₂‖`; ℝ tie witness at `2r`. |
| R2 | `Formal.Stats.AssignOcclusion.hungarian_n_target_unique` | finite `ι`, pairwise separation `>2r`, any `σ≠1`: strict cost increase. |
| R3 | `Formal.Stats.AssignOcclusion.assignment_lp_integrality` | any real `C`: `∃σ`, `P_σ` doubly stochastic, linear cost equals assignment cost, and `≤` every doubly stochastic `M`. |
| R4 | `Formal.Stats.AssignOcclusion.assignment_dual_certificate` | dual feasible `u,v`: lower bound, tightness iff, tight implies optimal. |
| R5 | `Formal.Stats.AssignOcclusion.gaussian_swap_bound` | `Δ,σ>0`, `δ∈(0,1/2]`: threshold iff. |
| R6 | `Formal.Stats.AssignOcclusion.spectral_collision_sep` | `Δ_f,σ_f>0`. |
| R7 | `Formal.Stats.AssignOcclusion.safe_occlusion_kmax` | `P₀≥0`, `Q,R,κ>0`, `k:ℕ`. |
| R8 | `Formal.Stats.AssignOcclusion.occludedVar_closed`, `Formal.Stats.AssignOcclusion.safe_horizon_floor` | closed form; floor horizon iff, `K` safe, `K+1` unsafe (needs `P₀ ≤ (R/κ)²`). |
| R9 | `Formal.Stats.AssignOcclusion.blind_vs_abort` | elementary corollary of R8: `c>0`, `a≤C`: cost `k_go c` for `k_go≤K`; `k_go c + C > a` for `K<k_go`. |

## Modelling assumptions taken as hypotheses

Variance recursion `P(k+1)=P(k)+Q` (defined as `occludedVar`); the cost model `blindCost`; the Chernoff-form expression in R5.

## Not formalized

Strong duality / existence of optimal potentials (Egerváry), the Hungarian algorithm's correctness, the Gaussian tail, uniqueness of the LP optimum.

## Trust

Kernel-checked; axiom audit generated into `formal/FormalTests/Axioms.lean` by the integrator.
