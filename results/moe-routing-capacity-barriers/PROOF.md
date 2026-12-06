# Mixture-of-Experts routing: auxiliary-loss range, capacity token drop, collision floor, top-k renormalization

## Setting

- `E >= 1` experts. A routing distribution is `f = (f_1, ..., f_E)` with `f_i >= 0`, `sum f_i = 1`, read as the fraction of tokens sent to expert `i` (top-1 routing) or as a mean router probability.
- Auxiliary loss (modelling simplification of Fedus, Zoph, Shazeer 2021, Sec. 2.2): `L_aux = E sum_i f_i^2`. The Switch loss is `E sum_i f_i P_i` with `f` the dispatched fraction and `P` the mean router probability; taking `P = f` is a simplification, and the results below do not describe the Switch loss with `f != P`.
- Capacity: each expert processes at most `C T / E` of `T` tokens (capacity factor `C > 0`); dropped fraction `D(f) = sum_i max(0, f_i - C/E)`. Real-valued fractions; integer rounding of capacities is ignored.
- FLOP model for Result 3: an MoE layer with `E` equal-cost experts activating `k`; the "speedup" is the ratio `E/k`.
- Top-k truncation: active set `S` with kept mass `m = sum_{i in S} p_i > 0`, `tau = 1 - m`, renormalized `p~_i = p_i/m` on `S`, `0` off `S`.

## Results

All results are elementary; they are listed so that the statements are exact.

1. `E sum f_i^2 = 1 + E sum (f_i - 1/E)^2`, hence `1 <= L_aux <= E` (`Formal.Stats.MoERouting.moe_aux_load_balance`). `L_aux = 1` iff `f_i = 1/E` for all `i` (`Formal.Stats.MoERouting.moe_aux_eq_one_iff_uniform`). `L_aux = E` is attained by one-hot routing (`Formal.Stats.MoERouting.moe_aux_max_attained`); uniqueness of the maximizer is not claimed.
2. For `sum f = 1`: `max(0, f_j - C/E) <= D(f)` for each `j` and `1 - C <= D(f)` (`Formal.Stats.MoERouting.moe_capacity_drop_lb`); hence `max(0, 1 - C) <= D(f)` (`Formal.Stats.MoERouting.moe_capacity_drop_min`), with equality at uniform routing `f_i = 1/E` (`Formal.Stats.MoERouting.moe_capacity_drop_uniform`). So `max(0, 1 - C)` is the minimum of `D` over all routings.
3. For `1 <= k <= E`: `E/k >= 1`, and `E/k > 1 iff k < E` (`Formal.Stats.MoERouting.moe_sparse_flops_ratio`). This is arithmetic of the FLOP model, with no claim about real throughput; it is trivial and is not a result about MoE.
4. For `E >= 2`, `sum p = 1`, any `j`: `sum p_i^2 >= p_j^2 + (1 - p_j)^2/(E - 1)` (`Formal.Stats.MoERouting.moe_collapse_renyi_lb`), with equality when the other experts all have mass `(1 - p_j)/(E - 1)` (`Formal.Stats.MoERouting.moe_collapse_renyi_attained`, which states the sum-to-one and equality for that routing).
5. For `p >= 0`, `sum p = 1`, `m > 0`: `sum_i |p~_i - p_i| = 2 tau` (`Formal.Stats.MoERouting.topk_renorm_tv_exact`); the total-variation distance is therefore `tau`.

## Proofs

1. Expand `(f_i - 1/E)^2` and use `sum f = 1`. `sum (f_i - 1/E)^2 = 0` iff every term vanishes. `f_i <= 1` gives `f_i^2 <= f_i`, so `sum f^2 <= 1`. One-hot: `sum f_i^2 = 1`.
2. The first bound is one term of a sum of nonnegative terms. `sum max(0, f_i - C/E) >= sum (f_i - C/E) = 1 - C`, and `D >= 0`. Uniform: each term is `max(0, (1 - C)/E)`.
3. `E/k >= 1 iff k <= E`.
4. Cauchy-Schwarz (variance of the other `E - 1` masses is nonnegative): `sum_{i != j} p_i^2 >= (sum_{i != j} p_i)^2/(E - 1)`. Equality case: constant masses.
5. On `S`: `p_i/m - p_i >= 0` sums to `1 - m`; off `S`: `p_i` sums to `1 - m`.

## Novelty and prior work

Known and elementary. Standard references: Result 1 is the variance decomposition `sum (f_i - 1/E)^2 = sum f_i^2 - 1/E`; Result 4 is Cauchy-Schwarz (Hardy, Littlewood, Polya, *Inequalities*, Ch. 2); Result 5 is the usual TV/L1 relation (Levin, Peres, Wilmer, *Markov Chains and Mixing Times*, Prop. 4.2). The load-balancing loss and capacity factor come from Shazeer et al. 2017 and Fedus et al. 2021 (Sec. 2.2 and the discussion of expert capacity); Results 1, 2, 4 and 5 are standard inequalities (variance identity, Cauchy-Schwarz, L1/TV of renormalization). No novelty is claimed.

## Verification

Lean module `formal/Formal/Stats/MoERouting.lean`. Python (`solved/moe_routing.py`, `tests/test_moe_routing.py`): exhaustive enumeration of simplex grids for the loss range and equality cases; exhaustive enumeration of all `E^T` token-to-expert assignments to check the drop fraction, both floors and attainment; construction of the truncated-renormalized vector and direct `L1` distance; grid check of the collision floor; input validation.

## Scope and limitations

Real-valued fractions (no integer capacities, no token ordering or priority rules, no dropped-token residual path), single layer, top-1 or mean-probability reading of `f`. No claim about training dynamics, collapse prevention by the loss, or measured speedup.
