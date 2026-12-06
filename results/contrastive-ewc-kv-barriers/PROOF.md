# InfoNCE lower bound on mutual information (finite), with four elementary identities

## Setting

`X, Y` finite. `P : X x Y -> R` is a joint law (`P >= 0`, `sum P = 1`) with strictly positive marginals `P_X, P_Y` (zero-probability outcomes are dropped). `I(X;Y) = sum P log(P/(P_X P_Y))` (nats). `K >= 1`. A *critic* is any `f : X x Y -> R`.

*Sampling model (definition of the InfoNCE loss).* Draw `x`; place the positive `y ~ P(.|x)` in slot `k`; fill the other `K-1` slots with independent draws from `P_Y`. The sample `(x, ys)` has probability `Q_k(x,ys) = P(x, ys_k) prod_{j != k} P_Y(ys_j)`. The loss is `L(f) = -(1/K) sum_k E_{Q_k} log softmax_k`, where `softmax_k = exp f(x,ys_k) / sum_j exp f(x,ys_j)`. (Slots are symmetric, so averaging over `k` equals the usual single-slot loss.)

## Results

1. (van den Oord, Li and Vinyals 2018; Poole et al. 2019.) For every critic `f`: `log K - L(f) <= I(X;Y)`. `infonce_lower_bound`.
2. `L(f) >= 0` for every critic. `infoNCE_nonneg`.
3. For a constant critic, `L = log K` (so the bound reads `0 <= I`). `infoNCE_const_critic`.
4. (Elementary.) For logits `s`, `K >= 1`, index `i0`: the per-sample loss `log sum_j exp(s_j - s_i0) >= 0`, and equals `log K` at tied logits. `infonce_sample_loss_basic`. This is a statement about the loss only; the earlier phrase "mutual-information cap `log K - L <= log K`" was `L >= 0`.
5. (Elementary identity; used in Wang and Isola 2020.) Unit `u, v` in a real inner product space, `tau > 0`: `-<u,v>/tau = (||u-v||^2 - 2)/(2 tau)`. `align_unif_decomp`.
6. (Elementary; completing the square; objective of Kirkpatrick et al. 2017 in the quadratic case.) `J(t) = (h2/2)(t-th2)^2 + (F/2)(t-th1)^2`, `h2, F > 0`: `J(t) = Jmin + ((h2+F)/2)(t - t*)^2` with `t* = (h2 th2 + F th1)/(h2+F)`, `Jmin = (1/2)(h2 F/(h2+F))(th2-th1)^2`; hence `Jmin <= J(t)`, `J(t) = Jmin` implies `t = t*`, and `Jmin > 0` if `th1 != th2`. `ewc_quadratic_minimizer`. Only the weighted-sum minimizer is claimed, not a Pareto front.
7. (Elementary; Cauchy-Schwarz.) `|<q,k>/sqrt d - <q,k_hat>/sqrt d| <= ||q|| eps/sqrt d` if `||k - k_hat|| <= eps`, `d > 0`. `kv_cache_logit_err`.
8. (Elementary arithmetic.) If `sum a = 1` and `sum_{i != s} a_i <= 1 - m` then `m <= a_s`. `attn_sink_floor`.

## Proofs

(1) Write `Q_k = P0 r_k` with `P0(x,ys) = P_X(x) prod_j P_Y(ys_j)` and `r_k = P(x,ys_k)/(P_X(x) P_Y(ys_k))`; `W = sum_k Q_k`. *Step 1 (pointwise Gibbs).* For fixed `(x,ys)`, `sum_k Q_k log softmax_k <= sum_k Q_k (log Q_k - log W)`: apply `sum a log(b/a) <= sum b - sum a` (from `log t <= t-1`) with `a_k = Q_k`, `b_k = W softmax_k`, `sum_k softmax_k = 1`. *Step 2.* If `Q_k > 0`, `log Q_k = log P0 + log r_k`, so `Q_k(log Q_k - log W) = Q_k log r_k - Q_k(log W - log P0)`; summing over `k`: `sum_k Q_k log r_k - W(log W - log P0)`. *Step 3 (marginalisation).* `sum_{x,ys} Q_k log r_k = I(X;Y)` for each `k`, because `sum_{ys} h(ys_k) prod_{j != k} P_Y(ys_j) = sum_y h(y)` for a probability vector `P_Y` (product of sums). Also `sum_{x,ys} Q_k = 1` and `sum P0 = 1`. *Step 4 (Gibbs).* `W/K` is a probability law on `X x Y^K` (`sum W = K`), `P0 > 0` is one too, so `KL(W/K || P0) >= 0`, i.e. `sum W (log W - log P0) >= K log K`. Combining, `sum_k E_{Q_k} log softmax_k <= K I - K log K`, which is `L >= log K - I`. (Informally this is the posterior-over-slot entropy argument `L >= H(slot | x, ys) = log K - I(slot; x, ys) >= log K - I(X;Y)`. Poole et al. 2019 instead obtain `I_NCE <= I` from the multi-sample NWJ bound (their Sec. 2.3) and a mixture argument (App. E); Step 4 resembles that mixture argument, but this proof was written independently and was not transcribed from it.)

(2) Each softmax is in `(0,1]`. (3) A constant critic has softmax `1/K` and `sum_{x,ys} Q_k = 1`. (4)-(8) are one-line algebra or Cauchy-Schwarz (`abs_real_inner_le_norm`).

## Novelty and prior work

`known`. (1) is the InfoNCE bound of van den Oord et al. 2018 and Poole et al. 2019 (van den Oord et al. 2018, Sec. 2.3; Poole et al. 2019, Sec. 2.3 and App. E); only the finite, exactly-sampled formalization is made here. (5): Wang and Isola 2020; (6): Kirkpatrick et al. 2017 (quadratic case); (7), (8) are elementary. Search record (2026-12-06): arXiv/Crossref title checks of the four sources; web search "Lean formalization InfoNCE mutual information bound" returned no Lean treatment; grep of Mathlib and this repository for `infonce`: nothing. The search may be incomplete. No novelty is claimed.

## Verification

Lean: `formal/Formal/Stats/ContrastiveInfo.lean`, reusing `Solved.Stats.finKL_nonneg` (`Formal.Stats.Divergence`). Python (`solved/contrastive_info.py`, `tests/test_contrastive_info.py`): the InfoNCE loss is computed by brute-force enumeration of all `|Y|^K` candidate tuples with exact `Fraction` sampling probabilities and interval-arithmetic logs; random joint laws and critics (`K <= 4`), the density-ratio critic, constant critic (`L = log K`), independent `X, Y` (`I = 0`), a hand-computed deterministic-pairing example (`log K - L = (1/2) log 2`), exact normalisation of slot probabilities, validation. Elementary parts: exact rational EWC minimizer vs stationarity and grid, exact alignment identity, exact Cauchy-Schwarz squares, sink arithmetic.

## Scope and limitations

* The bound is not claimed tight; it is slack for the constant critic and in the deterministic-pairing example. `log K - L -> I` as `K -> infinity` for the optimal critic is not claimed.
* Positive marginals are required; the critic is arbitrary (no optimal-critic existence statement is needed or made). Infinite spaces, continuous variables and finite-sample estimators are out of scope.
* Items 4-8 are elementary identities or inequalities, labelled as such; they carry no claim about EWC performance, representation quality or KV-cache behaviour.
