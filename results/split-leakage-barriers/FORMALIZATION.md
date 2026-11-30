# Formalization Notes: `split-leakage-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/SplitLeakage.lean`](../../formal/Formal/Stats/SplitLeakage.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.SplitLeakage.scaffold_leakage_floor` | Exact random-split scaffold-collision risk gain, Chebyshev size-biased dominance `p_unif ≤ p_coll`, Jensen concavity ceiling `p_unif ≤ 1 - (1 - f)^(m̄ - 1)`, and universal redundancy lower floor `f(1 - 1/m̄) ≤ p_coll`. |
| `Formal.Stats.SplitLeakage.kish_cluster_design_effect` | Exact Kish design effect `1 + (m - 1) ρ ∈ [1, m]` and effective sample size collapse `G ≤ N_eff ≤ G m` (`N_eff = G` at `ρ = 1`). |
| `Formal.Stats.SplitLeakage.y_randomization_null_r2` | Exact Y-randomization linear-projection expectation `E[‖P y‖²] = σ² tr(P)` and null variance-explained ratio `tr(P) / n`. |
| `Formal.Stats.SplitLeakage.mcshane_whitney_minimax` | Exact McShane–Whitney `L`-Lipschitz interpolating envelopes `[f_-, f_+]` on any pseudometric space and minimax pointwise optimality of `(f_- + f_+)/2` with radius `≤ L min_i d(z, x_i)`. |
| `Formal.Stats.SplitLeakage.loo_leverage_identity` | Exact pointwise LOO residual inflation `y_i - ỹ_i = (y_i - ŷ_i)/(1 - H_ii)` and training-vs-LOO MSE optimism inequality for `0 ≤ H_ii < 1`. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.SplitLeakage FormalTests.Axioms
python3 -m scripts.verify split-leakage-barriers
python3 -m unittest tests/test_split_leakage.py -v
```
