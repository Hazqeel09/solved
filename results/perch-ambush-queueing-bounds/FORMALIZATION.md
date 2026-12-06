# Formalization: `perch-ambush-queueing-bounds`

Module: `formal/Formal/Stats/PerchQueue.lean`; namespace `Formal.Stats.PerchQueue`; Lean 4.34.1 with Mathlib (toolchain as pinned in `formal/`).

| PROOF.md result | Lean theorem | Exact content |
| --- | --- | --- |
| 1 | `Formal.Stats.PerchQueue.erlangB_zero` | `erlangB 0 a = 1` for all real `a`. |
| 1 | `Formal.Stats.PerchQueue.erlangB_succ` | for `0 < a`, `erlangB (n+1) a = a * erlangB n a / (n + 1 + a * erlangB n a)`; `erlangB n a := (a^n/n!)/∑_{k∈range(n+1)} a^k/k!` |
| 2 | `Formal.Stats.PerchQueue.erlangB_strictAnti` | `0 < a → erlangB (n+1) a < erlangB n a` |
| 2 | `Formal.Stats.PerchQueue.erlangB_pos` | `0 < a → 0 < erlangB n a` |
| 3 | `Formal.Stats.PerchQueue.erlangB_strictMono_load` | `0 < a → a < b → erlangB (n+1) a < erlangB (n+1) b` |
| 4 | `Formal.Stats.PerchQueue.erlangB_one` | `0 < a → erlangB 1 a = a/(1+a)` |
| 4 | `Formal.Stats.PerchQueue.erlangB_two` | `0 < a → erlangB 2 a = (a^2/2)/(1+a+a^2/2)` |
| 5(a) | `Formal.Stats.PerchQueue.perch_energy_reduction` | `0 < Pfly`, `Pidle < Pfly`: ratio identity, `ρ < 1 →` ratio `< 1`, `Pidle = 0 →` ratio `= ρ` |
| 5(b) | `Formal.Stats.PerchQueue.alternating_zero_block` | positive `E N rate Pchg Es`: `E/Pchg ≤ N/rate ↔ rate ≤ N*Pchg/E`; `E = N*Es → N*Pchg/E = Pchg/Es` |
| 5(c) | `Formal.Stats.PerchQueue.peclet_flux_concentration` | `0 < Pe`: `1 < G ∧ Pe < G ∧ G < 1 + Pe`, `G = Pe/(1-exp(-Pe))` |
| 5(d) | `Formal.Stats.PerchQueue.ambush_sortie_capacity` | `0 < Pfly`, `0 < Ts`: `N*(Pfly*Ts) ≤ (1-ηres)*E ↔ N ≤ (1-ηres)*E/(Pfly*Ts)` |

Removed: `Formal.Stats.PerchQueue.erlang_b_blocking_exact` (hard-coded `B1`, `B2` as `let`s); replaced by `erlangB_one`, `erlangB_two` and `erlangB_strictAnti`.

## Modelling assumptions taken as hypotheses

None beyond the definition of `erlangB`. That this expression is the blocking probability of an M/M/n/n queue is the textbook definition (taken as the definition, not derived).

## Not formalized

Convexity of Erlang-B in the number of servers (Messerli 1972; Jagerman 1974); convexity properties in the load (Harel 1990); the Markov-chain derivation of the formula; the physical models behind the Péclet and energy statements.

## Trust

Kernel-checked; no `sorry`, axioms or `native_decide`. The axiom audit is generated in `formal/FormalTests/Axioms.lean` by the integrator from the catalogue.
