# Formalization Notes: `perch-ambush-queueing-bounds`

## Lean Module

- **Source:** [`formal/Formal/Stats/PerchQueue.lean`](../../formal/Formal/Stats/PerchQueue.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.PerchQueue.perch_energy_reduction` | Exact duty-cycle power reduction ratio and strict energy savings for $\rho < 1$. |
| `Formal.Stats.PerchQueue.erlang_b_blocking_exact` | Exact 1- vs. 2-server Erlang-B blocking dominance and quadratic $B_2(a) \le (a/2) B_1(a)$ collapse. |
| `Formal.Stats.PerchQueue.alternating_zero_block` | Exact zero-downtime alternating-agent arrival-rate ceiling $\lambda \le N P_{\mathrm{chg}} / E = P_{\mathrm{chg}} / E_s$. |
| `Formal.Stats.PerchQueue.peclet_flux_concentration` | Sharp global sandwich $\max(1, \mathrm{Pe}) < \mathrm{Pe} / (1 - e^{-\mathrm{Pe}}) < 1 + \mathrm{Pe}$ for all $\mathrm{Pe} > 0$. |
| `Formal.Stats.PerchQueue.ambush_sortie_capacity` | Exact usable-energy sortie count ceiling under reserve fraction $\eta_{\mathrm{res}}$. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.PerchQueue FormalTests.Axioms
python3 -m scripts.verify perch-ambush-queueing-bounds
python3 -m unittest tests/test_perch_queue.py -v
```
