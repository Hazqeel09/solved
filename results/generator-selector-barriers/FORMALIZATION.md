# Formalization Notes: `generator-selector-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/GenSelect.lean`](../../formal/Formal/Stats/GenSelect.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.GenSelect.gen_select_regret_decomp` | Exact nonnegative additive split of total shortfall into generator ceiling gap and selector regret. |
| `Formal.Stats.GenSelect.best_of_k_hit_sample_wall` | Exact threshold equivalence and two-sided sample-complexity sandwich for Best-of-$K$ hit probability. |
| `Formal.Stats.GenSelect.oracle_diminishing_returns` | Monotone diminishing marginal returns and universal $1/(K + 1)$ marginal ceiling for Best-of-$K$ expected maximum on $[0, 1]$. |
| `Formal.Stats.GenSelect.capture_fraction_bounds` | Normalized capture fraction $\kappa \in [0, 1]$ and irreducible generator-spread ceiling. |
| `Formal.Stats.GenSelect.scorer_noise_regret_bound` | Sharp $2\varepsilon$ top-1 selection regret bound, strict $> 2\varepsilon$ unique identification margin, and constructive attainment witness. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.GenSelect FormalTests.Axioms
python3 -m scripts.verify generator-selector-barriers
python3 -m unittest tests/test_generator_selector.py -v
```
