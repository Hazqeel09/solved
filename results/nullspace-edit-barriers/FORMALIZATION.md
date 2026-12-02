# Formalization Notes: `nullspace-edit-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/NullspaceEdit.lean`](../../formal/Formal/Stats/NullspaceEdit.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.NullspaceEdit.nullspace_zero_drift` | Identical preservation of protected activations under any update $\Delta \circ P$ with $P x_i = 0$. |
| `Formal.Stats.NullspaceEdit.min_norm_rank1_edit` | Unique minimum-norm rank-1 edit with exact Pythagorean excess $\|w' - w\|^2 = \|w^* - w\|^2 + \|w' - w^*\|^2$. |
| `Formal.Stats.NullspaceEdit.null_proj_rank1_edit` | Simultaneous preservation and target hit along $k_\perp$ with exact norm inflation factor $\|k\|^2 / \|k_\perp\|^2$. |
| `Formal.Stats.NullspaceEdit.seq_edit_orthogonality` | Exact sequential cross-key drift $\alpha_2\langle u_2, k_1\rangle$ and total squared norm decomposition. |
| `Formal.Stats.NullspaceEdit.edit_capacity_wall` | Linear consistency impossibility when $k \in \operatorname{span}\{p_j\}$ and $v \ne \langle w, k\rangle$. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.NullspaceEdit FormalTests.Axioms
python3 -m scripts.verify nullspace-edit-barriers
python3 -m unittest tests/test_nullspace_edit.py -v
```
