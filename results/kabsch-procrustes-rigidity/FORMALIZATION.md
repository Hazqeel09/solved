# Formalization Notes: `kabsch-procrustes-rigidity`

## Lean Module

- **Source:** [`formal/Formal/Geometry/KabschRigid.lean`](../../formal/Formal/Geometry/KabschRigid.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.KabschRigid.kabsch_trace_equiv` | Exact reduction of orthogonal point-cloud squared error to cross-covariance trace maximization. |
| `Formal.Geometry.KabschRigid.ortho_diag_trace_cap` | Orthogonal diagonal ceiling $|Q_{ii}| \le 1$ and singular-value trace bound $\sum \sigma_i Q_{ii} \le \sum \sigma_i$. |
| `Formal.Geometry.KabschRigid.so3_chiral_4sigma_gap` | Pure 3×3 algebraic proof of $Q_{00} + Q_{11} - Q_{22} \le 1$ on $\mathrm{SO}(3)$ and the exact $4\sigma_{\min}$ chiral reflection gap. |
| `Formal.Geometry.KabschRigid.rigid_perturb_rmsd_lip` | Coordinate perturbation Lipschitz bound $\varepsilon_x + \varepsilon_y$ under any linear isometry. |
| `Formal.Geometry.KabschRigid.centroid_opt_decomp` | Exact Pythagorean decoupling of optimal translation $t^* = \bar{y} - R\bar{x}$ from rotation. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.KabschRigid FormalTests.Axioms
python3 -m scripts.verify kabsch-procrustes-rigidity
python3 -m unittest tests/test_kabsch_rigid.py -v
```
