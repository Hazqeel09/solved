# Formalization Notes: `surrogate-paradox-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/SurrogateParadox.lean`](../../formal/Formal/Stats/SurrogateParadox.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.SurrogateParadox.surrogate_paradox_cone` | Exact 3×3 correlation-cone inequality, sharp surrogate-paradox barrier `ρ_TS² + ρ_SY² > 1`, and constructive 4-point uniform witness achieving `ρ_TY ≤ 0` whenever `ρ_TS² + ρ_SY² ≤ 1`. |
| `Formal.Stats.SurrogateParadox.mediation_prentice_decomp` | Exact linear mediation decomposition `β_YT = β_YS_T * β_ST + β_YT_S`, Prentice sign preservation, and direct-effect reversal threshold. |
| `Formal.Stats.SurrogateParadox.simpson_reversal_cone` | Exact two-stratum aggregation decomposition, impossibility under balance `p = q`, minimum stratum-imbalance floor `|p - q| > min(δ₁, δ₂) / |b₁ - b₂|`, and reversal witness. |
| `Formal.Stats.SurrogateParadox.manski_partial_id_bounds` | Exact Manski mean and ATE partial-identification sandwiches, sign-identifiability iff, and universal combined-missingness impossibility wall `q₁ + q₀ ≥ 1 → ATE_lower ≤ 0`. |
| `Formal.Stats.SurrogateParadox.confounding_bias_threshold` | Exact omitted-variable bias identity `τ_naive = τ + γ ρ_TU` and minimum confounder-strength floor `|γ| ≥ τ_naive`. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.SurrogateParadox FormalTests.Axioms
python3 -m scripts.verify surrogate-paradox-barriers
python3 -m unittest tests/test_surrogate_paradox.py -v
```
