# Formalization Notes: `structural-metric-barriers`

## Lean Module

- **Source:** [`formal/Formal/Geometry/StructMetric.lean`](../../formal/Formal/Geometry/StructMetric.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.StructMetric.gdt_ts_tm_bridge_bounds` | Exact four-threshold layer-cake sandwich pinning `TM(d, d₀)` from the GDT cutoff fractions `(f₁, f₂, f₄, f₈)`. |
| `Formal.Geometry.StructMetric.tm_cutoff_upper_bound` | Exact single-threshold two-sided sandwich `f_t / (1 + (t/d₀)²) ≤ TM(d, d₀) ≤ f_t + (1 - f_t) / (1 + (t/d₀)²)`. |
| `Formal.Geometry.StructMetric.gdt_ts_rmsd_markov_floor` | Exact multi-threshold Markov lower envelope `1 - (85 / 256) * RMSD² ≤ GDT_TS(d)`. |
| `Formal.Geometry.StructMetric.outlier_rmsd_tm_decoupling` | Exact single-outlier construction forcing `RMSD ≥ M` while keeping both `TM ≥ 1 - 1/L` and `GDT_TS ≥ 1 - 1/L`. |
| `Formal.Geometry.StructMetric.superposition_conflict` | Exact 4-point superposition witness where the unique RMSD minimizer strictly loses on both TM-score and GDT-TS. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.StructMetric FormalTests.Axioms
python3 -m scripts.verify structural-metric-barriers
python3 -m unittest tests/test_structural_metrics.py -v
```
