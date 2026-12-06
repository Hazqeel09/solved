# Formalization notes: `shared-frame-stereo-bounds`

Module: [`formal/Formal/Geometry/StereoBounds.lean`](../../formal/Formal/Geometry/StereoBounds.lean). Namespace `Formal.Geometry.StereoBounds`. Lean 4.34.1 with Mathlib. Status: `complete`: every result R1 to R8 of PROOF.md has a Lean theorem with the same hypotheses (R4 carries the hypothesis `z_max σ_d < f b`, which PROOF.md also states). R6 to R8 are elementary. The remark that the exact threshold exceeds the first-order one by the factor `1 + ε_z/z_max` is arithmetic and is not a separate Lean theorem.

| PROOF.md result | Lean theorem | Content (all hypotheses) |
| --- | --- | --- |
| R1 | `Formal.Geometry.StereoBounds.stereo_triang_envelope` | `f,b,d>0`, `|δd|≤σ<d`: error `≤ z²σ/(f b−zσ)` and `(z²/(f b))/(z/f)=z/b`, `z=f b/d`. |
| R2 | `Formal.Geometry.StereoBounds.stereo_depth_error_exact` | `f,b,d>0`, `0≤σ<d`: signed error identity for all `d+δd>0`; `∃ δd`, `|δd|≤σ`, error magnitude equals the envelope; for `σ>0`, `|err(+σ)| = z²σ/(f b+zσ)` strictly smaller. |
| R3 | `Formal.Geometry.StereoBounds.stereo_sensitivities` | `f,b,d>0`: `HasDerivAt` of depth and lateral maps; ratio `z/b`. |
| R4 | `Formal.Geometry.StereoBounds.exact_baseline_box` | `f,b,σ,ε>0`, `0<z_min≤z_max`, `z_max σ<f b`: iff with `z_max σ(z_max+ε)/(fε) ≤ b`. |
| R5 | `Formal.Geometry.StereoBounds.disparity_depth_box` | iff for first-order bound. |
| R6 | `Formal.Geometry.StereoBounds.common_mode_cancel` | inner product space, linear `L`, shared `δt` cancels; norm bound. |
| R7 | `Formal.Geometry.StereoBounds.subpixel_log_contrast` | `η∈(0,1]`, `ρ>0`: positivity of `M`, two iff thresholds, dark wall. |
| R8 | `Formal.Geometry.StereoBounds.baseline_sweet_spot` | `f,b,d_max,σ,ε>0`: iff. |

## Modelling assumptions taken as hypotheses

Bounded disparity error `|δd| ≤ σ_d`; positive disparity (`σ_d < d`, `z_max σ_d < f b`); rectified pinhole geometry; shared-frame perturbation model of R6.

## Not formalized

No Gaussian/statistical error propagation, no full 3D covariance, no calibration-error model beyond R6.

## Trust

Kernel-checked; axiom audit for these theorems is generated into `formal/FormalTests/Axioms.lean` by the integrator.
