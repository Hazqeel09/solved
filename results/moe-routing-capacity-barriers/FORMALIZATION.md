# Formalization: `moe-routing-capacity-barriers`

Module `formal/Formal/Stats/MoERouting.lean`, namespace `Formal.Stats.MoERouting`, Lean 4.34.1 / Mathlib.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1a | `Formal.Stats.MoERouting.moe_aux_load_balance` | `0 < E`, `f i >= 0`, `sum f = 1`: with `Laux = E * sum f_i^2`: `Laux = 1 + E * sum (f_i - 1/E)^2`, `1 <= Laux`, `Laux <= E`. |
| 1b | `Formal.Stats.MoERouting.moe_aux_eq_one_iff_uniform` | same hypotheses: `E * sum f_i^2 = 1 <-> forall i, f i = 1/E`. |
| 1c | `Formal.Stats.MoERouting.moe_aux_max_attained` | one-hot `f i = if i = j then 1 else 0`: `E * sum f_i^2 = E`. |
| 2a | `Formal.Stats.MoERouting.moe_capacity_drop_lb` | `0 < E`, `sum f = 1`, any `C`, any `j`: `max 0 (f j - C/E) <= D` and `1 - C <= D`. |
| 2b | `Formal.Stats.MoERouting.moe_capacity_drop_min` | `max 0 (1 - C) <= D`. |
| 2c | `Formal.Stats.MoERouting.moe_capacity_drop_uniform` | `sum_i max 0 (1/E - C/E) = max 0 (1 - C)`. |
| 3 | `Formal.Stats.MoERouting.moe_sparse_flops_ratio` | `1 <= k <= E`: `1 <= E/k` and `(1 < E/k <-> k < E)` (trivial arithmetic). |
| 4a | `Formal.Stats.MoERouting.moe_collapse_renyi_lb` | `2 <= E`, `sum p = 1`, any `j`: `p j^2 + (1 - p j)^2/(E-1) <= sum p_i^2`. |
| 4b | `Formal.Stats.MoERouting.moe_collapse_renyi_attained` | `2 <= E`, any `j`, `s`: for `p i = if i = j then s else (1-s)/(E-1)`: `sum p = 1` and `sum p_i^2 = s^2 + (1-s)^2/(E-1)`. |
| 5 | `Formal.Stats.MoERouting.topk_renorm_tv_exact` | `p >= 0`, `sum p = 1`, `0 < sum_{S} p`: `sum_i |p~_i - p_i| = 2*(1 - sum_S p)`, `p~ i = if i in S then p i / sum_S p else 0`. |

## Modelling assumptions taken as hypotheses

Routing fractions form a simplex (Results 1, 4, 5) or sum to one (Result 2); capacity `C/E` per expert in fractions of tokens; `L_aux` is `E sum f^2` rather than the Switch loss `E sum f_i P_i`.

## Not formalized

The corollary that the effective expert count `1/sum p_i^2` is bounded above by the reciprocal of the Result 4 floor (stated informally only); Uniqueness of the one-hot maximizer of `L_aux`; integer capacities and token-level drop semantics (checked only by enumeration in Python); any statement about learning dynamics.

## Trust

Checked by the Lean kernel; no `sorry`, no added axioms. The axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
