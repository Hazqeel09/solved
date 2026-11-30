# Formalization Notes: `potts-gauge-barriers`

## Lean Module

- **Source:** [`formal/Formal/Physics/PottsGauge.lean`](../../formal/Formal/Physics/PottsGauge.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.PottsGauge.zero_sum_gauge_optimality` | Exact zero-sum row/column gauge conditions and Pythagorean Frobenius-norm orthogonality `‖J'‖_F² = ‖J̃‖_F² + ‖J' - J̃‖_F²` with unique minimizer `J' = J̃`. |
| `Formal.Physics.PottsGauge.gauge_invariant_boltzmann` | Exact zero-sum field conditions and full Boltzmann distribution invariance under shifting `(h₁, h₂, J)` into zero-sum gauge. |
| `Formal.Physics.PottsGauge.multi_info_indep_floor` | Exact Pythagorean KL identity `KL(p ‖ r₁ ⊗ r₂) = I(X₁; X₂) + KL(p₁ ‖ r₁) + KL(p₂ ‖ r₂) ≥ I(X₁; X₂) ≥ 0`. |
| `Formal.Physics.PottsGauge.chow_liu_tree_optimality` | Exact Chow–Liu rooted-tree KL decomposition `KL(p ‖ p_T) = TotalCorrelation(p) - ∑_{i ≠ r} I(X_i; X_{par(i)})` and optimality of empirical conditional marginals over arbitrary `q_T`. |
| `Formal.Physics.PottsGauge.potts_logz_convexity` | Exact Bregman–KL identity for exponential-family log-partition functions and exact Jensen–Bregman convexity gap. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.PottsGauge FormalTests.Axioms
python3 -m scripts.verify potts-gauge-barriers
python3 -m unittest tests/test_potts_gauge.py -v
```
