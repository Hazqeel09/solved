# Formalization Notes: `multifidelity-funnel-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/MultiFidelity.lean`](../../formal/Formal/Stats/MultiFidelity.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.MultiFidelity.smith_cascade_optimality` | Exact adjacent-swap cost-difference identity and global `K!`-permutation optimality of sorting sequential screening stages by increasing `c_k / (1 - r_k)`. |
| `Formal.Stats.MultiFidelity.multifidelity_cv_threshold` | Universal Cauchy–Schwarz multi-fidelity variance floor, exact optimal `(n₁*, n₂*)` attainment, and sharp phase-transition cost ratio `c_Y / c_X < (1 - √(1 - ρ²)) / (1 + √(1 - ρ²))`. |
| `Formal.Stats.MultiFidelity.right_censoring_distortion` | Exact right-censoring mean bias `E[(Y - c)_+]`, 1-Lipschitz variance contraction `Var(min(Y, c)) ≤ Var(Y)`, and strict contraction when supported points straddle `c`. |
| `Formal.Stats.MultiFidelity.bayesian_voi_stopping` | Exact posterior variance reduction `σ̃² = σ⁴ / (σ² + τ²)`, distribution-free sharp VoI ceiling `(√(Δ² + σ̃²) - Δ) / 2`, and universal `σ̃ / 2` stopping threshold. |
| `Formal.Stats.MultiFidelity.cascade_yield_compounding` | Exact enrichment factorization, single-stage bottleneck ceiling `∏ p_k ≤ p_j`, Weierstrass/Bernoulli lower floor `1 - ∑ (1 - p_k) ≤ ∏ p_k`, and exponential loss ceiling `∏ p_k ≤ exp(-∑ (1 - p_k))`. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.MultiFidelity FormalTests.Axioms
python3 -m scripts.verify multifidelity-funnel-barriers
python3 -m unittest tests/test_multifidelity_funnel.py -v
```
