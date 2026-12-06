# Generator/selector bookkeeping, Best-of-K thresholds, diminishing returns, and scorer-noise regret

All results are elementary; the entry is a careful formalization, not new mathematics.

## Setting

(1) `w` a probability vector on `M` instances, `q_sel <= q_max <= 1`. (2) `K` independent draws, each a hit with probability `p in (0,1)` (**modelling assumption**: this gives hit probability `1-(1-p)^K`), tolerance `delta in (0,1)`. (3) Layer-cake form `mu(K) = sum_j Delta_j (1 - F_j^K)` with `Delta_j >= 0`, `sum Delta_j <= 1`, `F_j in [0,1]`; for a finite distribution on `[0,1]` with sorted values `v_1<...<v_n`, `v_0 = 0`, `Delta_j = v_j - v_{j-1}`, `F_j = P(X <= v_{j-1})`, this is the expected maximum of `K` i.i.d. draws (checked by enumeration in the tests; **not derived in Lean**). (4) reals `mu_rand <= mu_sel <= mu_oracle`, `mu_rand < mu_oracle`. (5) `|s_k - q_k| <= eps`, `k_sel` any maximizer of `s`.

## Results

1. (Bookkeeping identity; holds by `ring` plus monotonicity of weighted sums) `1 - E[q_sel] = (1 - E[q_max]) + (E[q_max] - E[q_sel])`, both terms `>= 0`. `Formal.Stats.GenSelect.gen_select_regret_decomp`.
2. `1-(1-p)^K >= 1-delta` iff `K >= K* = ln(1/delta)/(-ln(1-p))` for real `K > 0`, and `((1-p)/p) ln(1/delta) <= K* <= (1/p) ln(1/delta)`. `...best_of_k_hit_sample_wall`. Integer form: for `n : N`, the condition holds iff `ceil(K*) <= n`. `...best_of_k_nat_threshold`. (Pass@k form: Chen et al. 2021, arXiv:2107.03374.)
3. `g(K) = mu(K+1) - mu(K) >= 0`, `g(K+1) <= g(K)`, `(K+1) g(K) <= mu(K+1) <= 1`. `...oracle_diminishing_returns`. (Order statistics: David and Nagaraja 2003.)
4. `kappa = (mu_sel - mu_rand)/(mu_oracle - mu_rand) in [0,1]`, `mu_sel = mu_rand + kappa(mu_oracle - mu_rand)`, and `mu_oracle - mu_rand <= eps` implies `mu_sel - mu_rand <= eps`. `...capture_fraction_bounds`.
5. Top-1 regret `q_opt - q_sel <= 2 eps`; if every other candidate is more than `2 eps` below `q_opt` then `k_sel = k_opt`; and for every `eps >= 0` there is a two-candidate instance with `q_0 - q_1 = 2 eps` and `k_sel = 1` (argmax tie). `...scorer_noise_regret_bound`.

## Proofs

1. Monotone weighted sums. 2. Take logs: `(1-p)^K <= delta` iff `K (-ln(1-p)) >= ln(1/delta)`; use `ln t <= t-1` at `t = 1-p` and `t = 1/(1-p)`. 3. `g(K) = sum_j Delta_j F_j^K (1 - F_j) >= 0`, decreasing since `F_j^{K+1} <= F_j^K`; telescope `mu(K+1) = sum_{k<=K} g(k) >= (K+1) g(K)`. 4. Algebra. 5. `q_opt <= s_opt + eps <= s_sel + eps <= q_sel + 2 eps`; strict margin contradicts it for `k_sel != k_opt`; the instance exists by choosing scores equal.

## Novelty and prior work

Known/elementary. Order statistics and extreme values: David and Nagaraja, *Order Statistics*, 3rd ed., doi:10.1002/0471722162; pass@k estimator `1-(1-p)^k`: Chen et al., "Evaluating Large Language Models Trained on Code", arXiv:2107.03374; the `2 eps` bound is the standard approximate-argmax argument. No novelty is claimed and no search for earlier "generator-selector" decompositions was conducted beyond these references.

## Verification

Lean `formal/Formal/Stats/GenSelect.lean`. Python `tests/test_generator_selector.py`: exact integer search for the least sufficient `n` against `ceil(K*)` (mpmath interval enclosures), brute-force enumeration of all `K`-tuples versus the layer-cake form, exhaustive scorer/tie search on a grid, degenerate cases (point mass, `p` near 1, `delta` near 1) and validation.

## Scope and limitations

Independence of draws and the layer-cake identification are modelling assumptions. No claim about LLM pipelines beyond motivation. The attained `2 eps` instance has tied scores; strictly broken ties in favour of the best candidate give regret 0.
