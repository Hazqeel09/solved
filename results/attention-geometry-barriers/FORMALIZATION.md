# Formalization Notes: `attention-geometry-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/AttentionGeom.lean`](../../formal/Formal/Stats/AttentionGeom.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.AttentionGeom.window_truncation_error` | Exact sliding-window truncation TV $= \varepsilon$ and renormalized attention output bounds $2\varepsilon M$ and $\varepsilon D$. |
| `Formal.Stats.AttentionGeom.softmax_shift_and_lip` | Exact softmax shift invariance, $\max z \le \mathrm{LSE}(z) \le \max z + \ln n$, and global $\ell_\infty$ $1$-Lipschitz stability of $\mathrm{LSE}$. |
| `Formal.Stats.AttentionGeom.attention_dobrushin_collapse` | Exact Dobrushin pairwise diameter contraction $\|(Av)_{i_1} - (Av)_{i_2}\| \le (1 - \delta) D$ with overlap $\delta \in [0, 1]$. |
| `Formal.Stats.AttentionGeom.linear_attn_rank_wall` | Rank bound $\mathrm{rank}(\Phi_Q \Phi_K^\top) \le r$, impossibility of representing $I_n$ for $r < n$, and exact Frobenius residual floor $\|I_n - M\|_F^2 \ge n - r$. |
| `Formal.Stats.AttentionGeom.multihead_drop_error_bound` | Triangle pruning error bound and exact Pythagorean squared error for orthogonal multi-head outputs. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.AttentionGeom FormalTests.Axioms
python3 -m scripts.verify attention-geometry-barriers
python3 -m unittest tests/test_attention_geometry.py -v
```
