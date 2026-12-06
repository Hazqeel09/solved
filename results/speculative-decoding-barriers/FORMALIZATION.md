# Formalization: `speculative-decoding-barriers`

Module `formal/Formal/Stats/SpecDecode.lean`, namespace `Formal.Stats.SpecDecode`, Lean 4.34.1 / Mathlib. Finite vocabulary `Fin V`, real-valued `p, q`.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1 | `Formal.Stats.SpecDecode.spec_rejection_lossless` | `p q : Fin V -> R`, `0 <= p`, `0 <= q`, `sum p = 1`, `sum q = 1` imply `outputProb p q x = p x` for all `x`, where `outputProb = q x * min 1 (p x / q x) + rejectMass * residualDist` (`rejectMass = sum_y q y (1 - min 1 (p y/q y))`, `residualDist x = max 0 (p x - q x) / sum_y max 0 (p y - q y)`). |
| 2a | `Formal.Stats.SpecDecode.spec_accept_rate` | `0 <= p, q`: `sum_x q x * min 1 (p x / q x) = sum_x min (p x) (q x)`. |
| 2b | `Formal.Stats.SpecDecode.spec_accept_tv_identity` | `sum p = sum q = 1`: `sum min (p x) (q x) = 1 - (1/2) sum |p x - q x|`. |
| 3a' | `Formal.Stats.SpecDecode.spec_tokens_pattern_expectation` | For all real `alpha`, `gamma`: `sum_{s : Fin gamma -> Bool} acceptWeight alpha s * (leadAccepted gamma s + 1) = sum_{k < gamma+1} alpha^k`, `acceptWeight alpha s = prod_i (if s i then alpha else 1 - alpha)`; with `sum_acceptWeight`: the weights sum to 1. |
| 3a | `Formal.Stats.SpecDecode.spec_tokens_first_step` | For all real `alpha`, `gamma : N`: `tokensPerRound alpha gamma = sum_{k < gamma+1} alpha^k`, where `tokensPerRound alpha 0 = 1`, `tokensPerRound alpha (g+1) = (1-alpha)*1 + alpha*(1 + tokensPerRound alpha g)`. |
| 3b | `Formal.Stats.SpecDecode.spec_expected_tokens` | `0 <= alpha < 1`: `sum_{k<gamma+1} alpha^k = (1 - alpha^(gamma+1))/(1 - alpha)`, and `alpha > 0` implies it is `< 1/(1 - alpha)`. |
| 4a | `Formal.Stats.SpecDecode.spec_speedup_eq_closed_form` | `alpha != 1`, `0 <= c`: `specSpeedup alpha c gamma = (1 - alpha^(gamma+1))/((1-alpha)(gamma c + 1))`, with `specSpeedup = tokensPerRound / (gamma c + 1)`. |
| 4b | `Formal.Stats.SpecDecode.spec_speedup_crossover` | `0 < alpha < 1`, `0 < c`: for the closed-form `S`, `1 < S 1 <-> c < alpha` and `S gamma < 1/((1-alpha)(gamma c + 1))`. |
| 5 | `Formal.Stats.SpecDecode.spec_draft_gain_rule` | `0 < alpha < 1`, `0 < c`: `S gamma < S (gamma+1) <-> c(1 - alpha^(gamma+1)) < (1-alpha) alpha^(gamma+1) (gamma c + 1)`. |
| auxiliary | `Formal.Stats.SpecDecode.spec_accept_residual_pointwise` | `0 < q`, `sum p = 1`, `alpha := sum min(p,q) < 1`: pointwise accept-plus-residual identity and residual normalization (renamed from the previous `spec_rejection_lossless`). |

## Modelling assumptions taken as hypotheses or definitions

- The output law of the sampler is defined by total probability (`outputProb`); the underlying joint probability space is not built.
- I.i.d. acceptance with rate `alpha` is encoded by the product weights `acceptWeight` over all accept/reject patterns (`spec_tokens_pattern_expectation`, with `sum_acceptWeight` showing the weights sum to 1); the first-step recursion `tokensPerRound` gives the same value.
- The cost model `gamma c + 1` is the definition of `specSpeedup`.

## Not formalized

Sequence-level losslessness over many positions; dependence of `alpha` on the prefix; batched, tree and sampling-temperature variants; wall-clock behaviour.

## Trust

Checked by the Lean kernel; no `sorry`, no added axioms. The axiom audit for these theorems is generated into `formal/FormalTests/Axioms.lean` by the integrator.
