# Statement Correspondence — `moe-routing-capacity-barriers`

Formalized in [MoERouting.lean](../../formal/Formal/Stats/MoERouting.lean) under namespace `Formal.Stats.MoERouting`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Auxiliary load balance) | `Formal.Stats.MoERouting.moe_aux_load_balance` | Exact variance identity $E \sum f_i^2 = 1 + E \sum(f_i - 1/E)^2 \in [1, E]$. |
| Theorem 2 (Capacity token drops) | `Formal.Stats.MoERouting.moe_capacity_drop_lb` | Per-expert overflow floor and global $1 - C$ under-capacity drop floor. |
| Theorem 3 (Sparse FLOPs speedup) | `Formal.Stats.MoERouting.moe_sparse_flops_ratio` | Speedup $E/k \ge 1$ and strict equivalence $E/k > 1 \iff k < E$. |
| Theorem 4 (Rényi-2 collapse floor) | `Formal.Stats.MoERouting.moe_collapse_renyi_lb` | Sharp collision-sum lower bound $p_j^2 + (1 - p_j)^2/(E - 1) \le \sum p_i^2$. |
| Theorem 5 (Top-$k$ renorm $L^1$) | `Formal.Stats.MoERouting.topk_renorm_tv_exact` | Exact $L^1$ shift $\sum |\tilde p_i - p_i| = 2\tau$. |
