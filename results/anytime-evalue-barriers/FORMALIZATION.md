# Formalization Notes: `anytime-evalue-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/AnytimeEValue.lean`](../../formal/Formal/Stats/AnytimeEValue.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.AnytimeEValue.evalue_markov_and_mixture` | Exact Markov Type-I bound `P(E ≥ 1/α) ≤ α` and closure of e-values under convex mixtures and independent products. |
| `Formal.Stats.AnytimeEValue.ebh_fdr_arbitrary_dep` | Exact Wang–Ramdas e-BH false-discovery-rate bound `FDR ≤ α |H₀| / K ≤ α` under completely arbitrary dependence. |
| `Formal.Stats.AnytimeEValue.ebonf_fwer_and_ebh_power` | Exact e-Bonferroni arbitrary-dependence FWER bound `≤ α |H₀| / K`, e-BH self-consistency dominance over e-Bonferroni, and 2-outcome correlated-product invalidity witness. |
| `Formal.Stats.AnytimeEValue.selection_variance_ceiling` | Sharp Arnold–Groeneveld distribution-free winner's-curse ceiling `E[max_k Z_k] ≤ σ √(K - 1)` under arbitrary correlation. |
| `Formal.Stats.AnytimeEValue.subgaussian_max_ceiling` | Pisier–Massart sub-Gaussian finite-class selection-deflation ceiling `E[max_k Z_k] ≤ σ √(2 log K)`. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.AnytimeEValue FormalTests.Axioms
python3 -m scripts.verify anytime-evalue-barriers
python3 -m unittest tests/test_anytime_evalue.py -v
```
