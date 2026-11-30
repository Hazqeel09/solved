# Formalization Notes: `distance-geometry-barriers`

## Lean Module

- **Source:** [`formal/Formal/Geometry/DistGeom.lean`](../../formal/Formal/Geometry/DistGeom.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.DistGeom.schoenberg_gram_psd` | Exact Schoenberg–Young–Householder double-centered Gram reconstruction, zero-sum negative-type identity, Gram PSD identity, and pairwise trace identity in any real inner product space. |
| `Formal.Geometry.DistGeom.triangle_repair_floor` | Exact 3-point triangle-violation repair floors `‖d̃ - d‖₂² ≥ δ²/3` and `‖d̃ - d‖_∞ ≥ δ/3` with simultaneous attainment witness `(d₁₂ + δ/3, d₂₃ + δ/3, d₁₃ - δ/3)`. |
| `Formal.Geometry.DistGeom.simplex_dimension_wall` | Exact non-embeddability of `d + 2` equidistant points in `ℝ^d` and sharp average pairwise squared-distance ceiling `(2n/(n-1)) R²` in any real inner product space. |
| `Formal.Geometry.DistGeom.tm_score_rmsd_envelope` | Sharp two-sided TM-score vs. RMSD envelope `(1 + RMSD²/d₀²)⁻¹ ≤ TM ≤ 1 - 1/L + 1/(L(1 + L RMSD²/d₀²))`, exact uniform equality iff, and explicit single-outlier attainment. |
| `Formal.Geometry.DistGeom.rg_superposition_floor` | Exact cosine expansion and universal radius-of-gyration lower floor `|R_g(X) - R_g(Y)| ≤ RMSD(X, R Y)` over every linear isometry `R`. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.DistGeom FormalTests.Axioms
python3 -m scripts.verify distance-geometry-barriers
python3 -m unittest tests/test_distance_geometry.py -v
```
