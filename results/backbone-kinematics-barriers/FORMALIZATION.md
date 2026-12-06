# Formalization: `backbone-kinematics-barriers`

- Module: `formal/Formal/Geometry/BackboneKin.lean`, namespace `Formal.Geometry.BackboneKin`.
- Toolchain: Lean 4 with Mathlib as pinned in `formal/lake-manifest.json`.
- Status: `complete` for the results in PROOF.md.

| PROOF.md result | Lean theorem | Exact Lean statement |
| --- | --- | --- |
| 1 | `Formal.Geometry.BackboneKin.chain_reachability_bounds` | `E` seminormed group, `v : Fin n → E`: `‖Σ v i‖ ≤ Σ ‖v i‖ ∧ ∀ k, 2‖v k‖ − Σ ‖v i‖ ≤ ‖Σ v i‖`. |
| 2 | `Formal.Geometry.BackboneKin.chain_reachability_endpoints` | `E` real inner-product space, `‖e‖ = 1`, `b i ≥ 0`: `∃ v, (∀ i, ‖v i‖ = b i) ∧ ‖Σ v i‖ = Σ b i`; and for each `k` with `Σ_{i≠k} b i ≤ b k`, `∃ v, (∀ i, ‖v i‖ = b i) ∧ ‖Σ v i‖ = 2 b k − Σ b i`. |
| 3 | `Formal.Geometry.BackboneKin.two_link_cosine_closure` | `b₁, b₂ > 0`, `R ≥ 0`: `(∃ θ ∈ [0, π], R² = b₁² + b₂² − 2 b₁ b₂ cos θ) ↔ |b₁ − b₂| ≤ R ∧ R ≤ b₁ + b₂`. |
| 4 | `Formal.Geometry.BackboneKin.fixed_angle_torsion_span` | `b₁, b₃ ≥ 0`, `θ₁, θ₂ ∈ [0, π]`: `0 ≤ B`, `threeBondSqDist … φ = A − B cos φ` for all `φ`, and `threeBondSqDist … 0 ≤ threeBondSqDist … φ ≤ threeBondSqDist … π`. `threeBondSqDist` is defined by the explicit frame formula. |
| 5 | `Formal.Geometry.BackboneKin.discrete_fenchel_closed` | `E` real inner-product space, `n ≥ 2`, `b i > 0`, `‖u i‖ = 1`, `Σ b i • u i = 0`: `2π ≤ Σ sphDist (u i) (u (nextIdx i))`, `sphDist a b = arccos ⟪a, b⟫`, `nextIdx i = (i+1) mod n`. |
| 6 | `Formal.Geometry.BackboneKin.torsion_lever_arm_bound` | `⟪r_perp, e⟫ = 0`, `‖e‖ = ‖r_perp‖`: with `r = r_par + r_perp`, `r' = r_par + cos Δφ • r_perp + sin Δφ • e`: `‖r' − r‖ = 2‖r_perp‖ |sin(Δφ/2)|` and `‖r' − r‖ ≤ ‖r_perp‖ |Δφ|`. |

## Modelling assumptions taken as hypotheses

- Result 4: the frame parametrisation of the three bond vectors is the definition of `threeBondSqDist`.
- Result 6: the orthogonal vector `e` is a hypothesis; no cross product or rotation group is used.

## Not formalized

- That the minimum is `0` when no bond dominates (`2 max b < Σ b`), and that every end-to-end distance strictly between the extremes is attained.
- Fenchel's theorem for smooth curves; only the closed-polygon statement of Result 5.

## Trust

Kernel-checked Lean 4; axiom audit generated in `formal/FormalTests/Axioms.lean` (standard axioms
only). No `sorry`, `native_decide` or custom axioms.
