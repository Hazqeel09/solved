# Statement Correspondence — `mg1-queue-heavy-traffic-barriers`

Formalized in [QueueTraffic.lean](../../formal/Formal/Stats/QueueTraffic.lean) under namespace `Formal.Stats.QueueTraffic`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Little's Law) | `Formal.Stats.QueueTraffic.littles_law_stab` | Utilization stability $\lambda < 1/\mathbb{E}[S]$ and linear occupancy $L = \lambda W$. |
| Theorem 2 (M/D/1 vs. M/M/1) | `Formal.Stats.QueueTraffic.pk_md1_vs_mm1_half` | Exact factor-of-2 Pollaczek-Khinchine deterministic service advantage. |
| Theorem 3 (Heavy traffic) | `Formal.Stats.QueueTraffic.heavy_traffic_blow` | Exact $1/(1 - \rho)$ waiting-time explosion lower bound. |
| Theorem 4 (Kingman G/G/1) | `Formal.Stats.QueueTraffic.kingman_gg1_mono` | Strict monotonicity in arrival variance $C_a^2$ and utilization $\rho$. |
| Theorem 5 (Server pooling) | `Formal.Stats.QueueTraffic.pooling_wait_drop` | Exact $k$-fold waiting-time reduction under pooled capacity. |
