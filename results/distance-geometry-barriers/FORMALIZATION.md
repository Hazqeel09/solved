# Formalization: `distance-geometry-barriers`

- Module: `formal/Formal/Geometry/DistGeom.lean`, namespace `Formal.Geometry.DistGeom`.
- Toolchain: Lean 4 with Mathlib as pinned in `formal/lake-manifest.json`.
- Status: `complete` for the results in PROOF.md.

| PROOF.md result | Lean theorem | Exact Lean statement |
| --- | --- | --- |
| 1 | `Formal.Geometry.DistGeom.schoenberg_gram_psd` | `E` real inner-product space, `0 < n`, `x : Fin n → E`, `D = ‖x i − x j‖²`, `y = x − x̄`, `G = ⟪y i, y j⟫`: (1) zero-sum `v` gives `ΣΣ v v D = −2‖Σ v i • x i‖² ∧ ≤ 0`; (2) all `v`: `ΣΣ v v G = ‖Σ v i • y i‖² ∧ 0 ≤`; (3) `G i j = −(1/2)(D i j − rowmean − colmean + grandmean)`; (4) `ΣΣ D = 2n Σ‖y i‖²`. |
| 2 | `Formal.Geometry.DistGeom.schoenberg_realizability` | `0 < n`, `D : Fin n → Fin n → ℝ` symmetric with zero diagonal: `(∃ x : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, D i j = ‖x i − x j‖²) ↔ (∀ v, 0 ≤ ΣΣ v i v j dcGram D i j)` and the same existence `↔ (∀ v, Σ v = 0 → ΣΣ v i v j D i j ≤ 0)`. |
| 3 | `Formal.Geometry.DistGeom.triangle_repair_floor` | `d₁₂ + d₂₃ < d₁₃`, `δ = d₁₃ − d₁₂ − d₂₃`: all reals `t` with `t₁₃ ≤ t₁₂ + t₂₃` satisfy both floors; the triple `(d₁₂ + δ/3, d₂₃ + δ/3, d₁₃ − δ/3)` satisfies the constraint with equality and attains both floors. |
| 4 | `Formal.Geometry.DistGeom.simplex_dimension_wall` | `a > 0`: (1) no `x : Fin (d+2) → (Fin d → ℝ)` with all `i ≠ j` squared distances `a²`; (2) real inner-product space, `2 ≤ n`, `R ≥ 0`, `‖x i‖ ≤ R`: `(ΣΣ ‖x i − x j‖²)/(n(n−1)) ≤ (2n/(n−1)) R²`. |
| 5 | `Formal.Geometry.DistGeom.tm_score_rmsd_envelope` | `0 < L`, `d₀ > 0`, `d i ≥ 0`, `tm = (1/L)Σ(1 + (d i/d₀)²)⁻¹`, `ubar = RMSD²/d₀²`: `(1+ubar)⁻¹ ≤ tm`, `tm = (1+ubar)⁻¹ ↔ ∀ i j, d i = d j`, the upper bound, and for all `r ≥ 0` the outlier profile has `RMSD² = r²` and equality in the upper bound. |
| 6 | `Formal.Geometry.DistGeom.rg_superposition_floor` | `w ≥ 0`, `R` linear isometry: the cosine expansion of `Σ w ‖X − R Y‖²` and `|rgX − rgY| ≤ √(Σ w ‖X i − R (Y i)‖²)`. |

Helper definition and lemmas in the module: `dcGram`, `dcGram_quad`, `dcGram_dist`.

## Modelling assumptions taken as hypotheses

- Result 2 assumes `D` symmetric with zero diagonal (necessary for an embedding).
- Result 5 treats a fixed deviation profile with free `d₀`; it is not the published TM-score.

## Not formalized

- Rank of the embedding (dimension at most `n − 1`): the Lean statement embeds in `ℝⁿ`.
- Uniqueness of the repair minimiser; repair under all three triangle inequalities and
  non-negativity; attainment in Result 4(b).
- The published TM-score (maximum over superpositions, `d₀(L)`, target-length normalisation).

## Trust

Kernel-checked Lean 4; axiom audit generated in `formal/FormalTests/Axioms.lean` (standard axioms
only). No `sorry`, `native_decide` or custom axioms.
