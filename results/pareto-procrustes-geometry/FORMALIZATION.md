# Formalization: `pareto-procrustes-geometry`

- Module: `formal/Formal/Geometry/ParetoRMSD.lean`, namespace `Formal.Geometry.ParetoRMSD`.
- Toolchain: Lean 4 with Mathlib as pinned in `formal/lake-manifest.json`.
- Status: `complete` for the results in PROOF.md (statements as restated there; the earlier vacuous
  clause of `linear_scalarization_blindness` has been replaced).

| PROOF.md result | Lean theorem | Exact Lean statement |
| --- | --- | --- |
| 1 (a)-(d) | `Formal.Geometry.ParetoRMSD.linear_scalarization_blindness` | For all real `t, w₁, w₂`: (a) the gap identity; (b) `0 < t → t < 1 → StrictlyPareto (threePointFront t) 1`; (c) `1/2 < t → 0 < w₁ → 0 < w₂ →` margin inequality `∧ ∃ x, linScal ![w₁,w₂] F x < linScal ![w₁,w₂] F 1`; (d) `t ≤ 1/2 → ∀ x, linScal ![1,1] F 1 ≤ linScal ![1,1] F x`, with `F = threePointFront t`. |
| 2 (a)-(c) | `Formal.Geometry.ParetoRMSD.chebychev_pareto_completeness` | `0 < m`, `z i < f x i`: (a) weakly Pareto `x*` gives weights `(f x* i − z i)⁻¹ > 0`, `chebyObj … x* = 1`, `1 ≤ chebyObj … x`; (b) `w > 0`, `ε > 0`, global minimizer of `augChebyObj` is `StrictlyPareto`; (c) `γ, ε > 0`, `ε ≤ γ/m`, `1 + γ ≤ chebyObj … x` for `f x ≠ f x*` gives `augChebyObj … x* < augChebyObj … x`. |
| 3 (a)-(c) | `Formal.Geometry.ParetoRMSD.hypervolume_strict_monotonicity` | `0 < k`, `a` strictly increasing, `b` strictly decreasing, `a i < r₁`, `b i < r₂`: `0 < hv2D ≤ (r₁ − a 0)(r₂ − b (k−1))`; the `Function.update` strip-sum change identity and strict increase of `hv2D`; the strip-splitting identity of (c) (a statement about the single strip, not about `hv2D` of a longer front). The replacement identity is for the strip sum `hv2D` of the updated arrays, which is the true hypervolume only when the updated front stays sorted; this is not assumed or proved. |
| 4 | `Formal.Geometry.ParetoRMSD.centroid_and_rmsd_triangle` | `G : Subgroup (E ≃ₗᵢ[ℝ] E)`, `w ≥ 0`, `Σ w = 1`: the centroid identity for all `t`; `rmsd w X Z ≤ rmsd w X Y + rmsd w Y Z`; `0 ≤ optRmsd G w X Y`, symmetry, and triangle inequality, where `optRmsd` is `sInf` over `R ∈ G`. |
| 5 (a)-(d) | `Formal.Geometry.ParetoRMSD.drmsd_sqrt2_and_chiral_gap` | (a) variance identity, `drmsdSq ≤` it, `drmsd ≤ √2 · optRmsd G w Xc Yc` (centred clouds `Xc`, `Yc`) and `drmsd w X Y ≤ √2 · rmsd w X Y` for arbitrary `X`, `Y`; (b) `2 ≤ N`: `drmsdOffdiagSq X Y ≤ (2N/(N−1)) · rmsdSq (unifW N) (X − X̄) (Y − Ȳ)`; (c) `∀ k > 0`, the witness (equal centroids, so uncentred = centred `rmsdSq`) has `rmsdSq = 1`, `drmsdSq = 2 · rmsdSq`, `drmsdOffdiagSq = (2N/(N−1)) · rmsdSq`; (d) `r > 0`: pairwise squared distances of `regTet r` and its negative agree; for all real `R` with `RᵀR = 1`, `det R = 1` and `t`, `4 r² ≤ (1/4) Σ ‖X_i − (R(−X_i) + t)‖²`; equality for `diag(1,−1,−1)`, `t = 0`. |

Also in the module: `WeaklyPareto`, `StrictlyPareto`, `threePointFront`, `linScal`, `chebyObj`,
`augChebyObj`, `hv2D`, `nextX`, `centroid`, `rmsdSq`, `rmsd`, `optRmsd`, `drmsdSq`, `drmsd`,
`drmsdOffdiagSq`, `regTet`.

## Modelling assumptions taken as hypotheses

- Result 2 assumes a strict utopia point `z i < f x i` for every feasible `x`.
- Result 5 requires probability weights; (c) is stated only for uniform weights.

## Not formalized

- Bowman's and Steuer-Choo's results are proved only in the form 2(a)-(c), under the restriction
  that the utopia point is strict: `z i < f x i` for every feasible `x` and every `i`. The feasible
  set `X` is arbitrary (nonconvex allowed).
- That a point inserted into a front gives the hypervolume gain of the longer front (3(c)
  is the strip arithmetic; the full statement is tested in Python only).
- Sharpness of `√2` for odd `N`; `d_G(X,Y) = 0 ⇒ X ≅ Y`.

## Trust

Kernel-checked Lean 4; axiom audit generated in `formal/FormalTests/Axioms.lean` (standard axioms
only). No `sorry`, `native_decide` or custom axioms.
