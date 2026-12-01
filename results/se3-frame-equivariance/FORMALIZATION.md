# Formalization Notes: `se3-frame-equivariance`

## Lean Module

- **Source:** [`formal/Formal/Geometry/SE3Frames.lean`](../../formal/Formal/Geometry/SE3Frames.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.SE3Frames.se3_group_action_laws` | Associativity, two-sided inverse, and orthogonality closure of the $\mathrm{SE}(d)$ rigid-frame group action. |
| `Formal.Geometry.SE3Frames.fape_se3_invariance` | Exact invariance of local frame coordinates $T_i^{-1} x_j$ and clipped Frame-Aligned Point Error under independent global rigid motions. |
| `Formal.Geometry.SE3Frames.reflection_signed_vol_flip` | Any $Q \in O(3)$ with $\det(Q) = -1$ preserves all squared distances while strictly negating signed triple-product volumes. |
| `Formal.Geometry.SE3Frames.ipa_attention_equivariance` | Exact $\mathrm{SE}(d)$ invariance of IPA pairwise squared distances and local-frame attention aggregation for normalized weights. |
| `Formal.Geometry.SE3Frames.pair_monge_1d_obstruction` | Exact Monge cancellation for 1D additive potentials and universal $\ell_\infty$ ($|\Delta|/4$) and $\ell_2^2$ ($\Delta^2/4$) approximation floors for 2D interaction matrices. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.SE3Frames FormalTests.Axioms
python3 -m scripts.verify se3-frame-equivariance
python3 -m unittest tests/test_rigid_frames.py -v
```
