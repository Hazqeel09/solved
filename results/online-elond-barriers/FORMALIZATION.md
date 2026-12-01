# Formalization Notes: `online-elond-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/OnlineELOND.lean`](../../formal/Formal/Stats/OnlineELOND.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.OnlineELOND.elond_online_fdr_control` | Pathwise and expected arbitrary-dependence FDR control $\mathrm{FDR} \le \alpha \sum_{t \in \mathcal{H}_0} \gamma_t \le \alpha$ for online e-LOND. |
| `Formal.Stats.OnlineELOND.elond_dominates_bonferroni` | Exact $(R_{t-1} + 1)$-fold relaxation of e-LOND over online Bonferroni, strict whenever $R_{t-1} \ge 1$. |
| `Formal.Stats.OnlineELOND.amdahl_speedup_ceiling` | Exact Amdahl speedup bounds $1 \le S(s, p) \le \min(p, 1/s)$ with strict ceiling $S(s, p) < 1/s$ for $s < 1$. |
| `Formal.Stats.OnlineELOND.roofline_latency_floor` | Exact Roofline throughput ceiling $\min(P, (W/Q)B)$ and sharp phase transition at ridge point $I^* = P/B$. |
| `Formal.Stats.OnlineELOND.successive_halving_budget` | Exact round-wise cost invariance and total budget ceiling $\le R n_0 r_0$ for geometric successive halving. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.OnlineELOND FormalTests.Axioms
python3 -m scripts.verify online-elond-barriers
python3 -m unittest tests/test_online_elond.py -v
```
