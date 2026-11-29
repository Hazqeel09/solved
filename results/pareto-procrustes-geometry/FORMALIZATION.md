# Formalization Notes: `pareto-procrustes-geometry`

## Lean Module

- **Source:** [`formal/Formal/Geometry/ParetoRMSD.lean`](../../formal/Formal/Geometry/ParetoRMSD.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.ParetoRMSD.linear_scalarization_blindness` | Exact bi-objective gap identity `w₁t + w₂t - min(w₂, w₁) = (2t - 1)min(w₁, w₂) + t|w₁ - w₂|`, strict blindness for `t ∈ (1/2, 1)`, and exact phase transition at `t = 1/2`. |
| `Formal.Geometry.ParetoRMSD.chebychev_pareto_completeness` | Weighted Chebychev completeness for all weakly Pareto points, augmented Chebychev strict Pareto guarantee for all `w > 0, ε > 0`, and explicit recovery threshold `0 < ε ≤ γ / m`. |
| `Formal.Geometry.ParetoRMSD.hypervolume_strict_monotonicity` | Exact 2D hypervolume positivity, box ceiling via telescoping widths, unified boundary/interior single-point improvement identity, and closed-form non-dominated insertion gain. |
| `Formal.Geometry.ParetoRMSD.centroid_and_rmsd_triangle` | Exact weighted centroid Pythagorean optimality in any real inner product space, Minkowski triangle inequality for coordinate RMSD, and symmetry + triangle inequality for `optRmsd` over any subgroup `G` of linear isometries (`O(d)`, `SO(d)`). |
| `Formal.Geometry.ParetoRMSD.drmsd_sqrt2_and_chiral_gap` | Universal deterministic sharp `√2` ceiling `dRMSD ≤ √2 · RMSD_opt` with exact translation-defect identity, exact finite-`N` off-diagonal `√(2N/(N-1))` scaling, exact even-`N = 2k` attainment, and 3D regular-tetrahedron chiral blindness (`dRMSD = 0`, `SO(3)-RMSD = 2r`) via `(R₁₁ + R₂₂)² + (R₁₂ - R₂₁)² = (1 + R₀₀)²`. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.ParetoRMSD FormalTests.Axioms
python3 -m scripts.verify pareto-procrustes-geometry
python3 -m unittest tests/test_pareto_procrustes.py -v
```
