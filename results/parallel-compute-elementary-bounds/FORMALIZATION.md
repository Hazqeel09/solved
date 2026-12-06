# Formalization notes: `parallel-compute-elementary-bounds`

- **Module:** [`formal/Formal/Stats/ComputeScaling.lean`](../../formal/Formal/Stats/ComputeScaling.lean) (new; split from `OnlineELOND.lean`)
- **Namespace:** `Formal.Stats.ComputeScaling`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.ComputeScaling.amdahl_speedup_ceiling` | `0 ≤ p < 1`, `1 ≤ k₁ ≤ k₂`: `1 ≤ S k₁`, `S k₁ ≤ S k₂`, `0 < p → S k₂ < 1/(1-p)`. |
| 1 | `Formal.Stats.ComputeScaling.amdahl_speedup_le_factor` | `0 ≤ p ≤ 1`, `1 ≤ k`: `1/(1 - p + p/k) ≤ k`. |
| 2 | `Formal.Stats.ComputeScaling.roofline_latency_floor` | With `T_min := max (F/P) (B/β)` (definition), `0 ≤ F`, `B, P, β > 0`: the two regime identities. |
| 2 | `Formal.Stats.ComputeScaling.roofline_throughput_bound` | `0 ≤ F`, `B, P, β, T > 0`, `F/P ≤ T`, `B/β ≤ T` (model assumption as hypotheses): `F/T ≤ min P ((F/B) β)`. |
| 3 | `Formal.Stats.ComputeScaling.successive_halving_budget` | `η = 2` case of the bound. |
| 3 | `Formal.Stats.ComputeScaling.successive_halving_budget_eta` | Any real `η`, `0 ≤ b₀`, `n r η^r ≤ N₀` for `r < R`: `∑ n r (b₀ η^r) ≤ R N₀ b₀`. |
| 3 | `Formal.Stats.ComputeScaling.successive_halving_budget_tight` | `η > 0`, `n r = N₀/η^r`: sum `= R N₀ b₀`. |

## Modelling assumptions taken as hypotheses

- Roofline: `F/P ≤ T` and `B/β ≤ T` are hypotheses of `roofline_throughput_bound`; `T_min` is a definition.
- Successive halving: the counts `n r` are hypothesised to satisfy `n r η^r ≤ N₀`.

## Not formalized

- Sharpness of Amdahl's ceiling; derivation of the Roofline model; any halving survival/regret guarantee.

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: `formal/FormalTests/Axioms.lean` (generated; the new module must be added to `formal/Formal.lean`).
