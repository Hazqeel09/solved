# Formalization Notes: `steric-packing-barriers`

## Lean Module

- **Source:** [`formal/Formal/Geometry/StericPack.lean`](../../formal/Formal/Geometry/StericPack.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.StericPack.clash_free_rg_lower_floor` | Exact centroid-vs-pairwise $R_g^2$ identity and clash-free floor $R_g^2 \ge \frac{N-1}{2N} d_{\min}^2$. |
| `Formal.Geometry.StericPack.excluded_volume_radius_wall` | Excluded-volume enclosing radius lower bound $r(N^{1/d} - 1) \le R$. |
| `Formal.Geometry.StericPack.lennard_jones_global_min` | Exact global minimum $-\varepsilon$ uniquely at $r^6 = 2\sigma^6$, root at $r = \sigma$, and strict repulsion for $r < \sigma$. |
| `Formal.Geometry.StericPack.clash_repair_displacement` | Sharp minimal squared displacement $\delta^2 / 2$ to resolve a steric overlap of depth $\delta > 0$. |
| `Formal.Geometry.StericPack.coordination_angle_ceiling` | Spherical neighbor cosine ceiling $1 - d_{\min}^2 / (2 R^2)$ and Rankin's obtuse-angle packing ceiling $M \le 1 + 1/\alpha$. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.StericPack FormalTests.Axioms
python3 -m scripts.verify steric-packing-barriers
python3 -m unittest tests/test_steric_packing.py -v
```
