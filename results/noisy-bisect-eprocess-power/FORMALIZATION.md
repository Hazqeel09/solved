# Formalization — `noisy-bisect-eprocess-power`

Module: [NoisyBisect.lean](../../formal/Formal/Stats/NoisyBisect.lean). Namespace: `Formal.Stats.NoisyBisect` (probability material in `Formal.Stats.NoisyBisect.FinProb`). Toolchain: Lean 4.34.1, Mathlib (as pinned in `lake-manifest.json`). Imports only Mathlib.

Definitions: `Strategy k` (decision tree of depth `k` over `Nat`), `Strategy.run`; `FinProb Omega` (finite weights, nonnegative, sum 1), `FinProb.E`; `iterE P n h F` (expectation over `n` further i.i.d. draws, histories newest first); `wealth b Y mu` (betting wealth, `K [] = 1`, `K (omega :: h) = K h * (1 + b h * (Y omega - mu))`); `growthProxy Y mu lam omega = u - u^2` with `u = lam * (Y omega - mu)`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.NoisyBisect.bisect_query_tight` | For naturals `k`, `N`: `(exists sigma : Strategy k, forall x < N, sigma.run x = x) <-> N <= 2^k`. |
| 1 (lemmas) | `Formal.Stats.NoisyBisect.Strategy.image_card_le`, `Formal.Stats.NoisyBisect.exists_bisect_strategy` | For every strategy and finite set `S`: `|S.image sigma.run| <= 2^k`; for all `k`, `lo` there is a `k`-query strategy with `sigma.run x = x` on `[lo, lo + 2^k)`. |
| 2 | `Formal.Stats.NoisyBisect.FinProb.union_bound` | For a finite probability space and events `A : iota -> Omega -> Prop` (`iota` finite): `E[1_{exists i, A i}] <= sum_i E[1_{A i}]`. |
| 2 | `Formal.Stats.NoisyBisect.FinProb.noisy_bisect_union` | For `0 < k`, `A : Fin k -> Omega -> Prop` with `E[1_{A i}] <= delta / k` for all `i`: `E[1_{exists i, A i}] <= delta`. |
| 3 | `Formal.Stats.NoisyBisect.log_wealth_quad_lb` | For real `u` with `-1/2 <= u`: `u - u^2 <= Real.log (1 + u)`. |
| 4 | `Formal.Stats.NoisyBisect.FinProb.iterE_wealth` | If `P.E Y = mu`: for every stake function `b`, `n` and history `h`, `iterE P n h (wealth b Y mu) = wealth b Y mu h` (so `E K_n = 1` at `h = []`). |
| 4 | `Formal.Stats.NoisyBisect.FinProb.wealth_nonneg` | If every factor `1 + b h (Y omega - mu)` is `>= 0`, then `wealth b Y mu h >= 0` for all `h`. |
| 4 | `Formal.Stats.NoisyBisect.FinProb.wealth_markov` | If `P.E Y = mu`, all factors `>= 0`, `0 < alpha`: `iterE P n [] (fun h => if 1/alpha <= wealth b Y mu h then 1 else 0) <= alpha`. |
| 5 | `Formal.Stats.NoisyBisect.FinProb.expected_log_wealth_ge` | For any law `P`, `Y`, `mu`, constant stake `lam` with `|lam (Y omega - mu)| <= 1/2` for all `omega`: `n * (lam * (P.E Y - mu) - lam^2 * P.E (Y - mu)^2) <= iterE P n [] (log (wealth (const lam) Y mu h))`. |
| 5 | `Formal.Stats.NoisyBisect.FinProb.sample_size_expected_log` | Same hypotheses, `0 < g := lam * (P.E Y - mu) - lam^2 * P.E (Y - mu)^2` and `log (1/alpha) / g <= n`: `log (1/alpha) <= iterE P n [] (log (wealth (const lam) Y mu h))`. |
| 6 | `Formal.Stats.NoisyBisect.FinProb.power_chebyshev` | Same bound hypothesis on `lam`; with `Z = growthProxy Y mu lam`, `g = P.E Z`, if `log (1/alpha) < n g`: `iterE P n [] (if wealth < 1/alpha then 1 else 0) <= n * P.E (Z - g)^2 / (n g - log (1/alpha))^2`. |
| 6 (lemmas) | `FinProb.E_growthProxy`, `FinProb.log_wealth_ge_proxy`, `FinProb.log_wealth_const`, `FinProb.iterE_sum`, `FinProb.iterE_second_moment`, `FinProb.iterE_peel`, `FinProb.iterE_mono`, `FinProb.iterE_const`, `FinProb.iterE_mul_const` | `E Z = lam (E Y - mu) - lam^2 E (Y - mu)^2`; pathwise `sum Z <= log K`; `log K = sum log(1 + lam (Y - mu))`; additivity `iterE n h (sum g) = n E g + sum_h g`; second moment `iterE n h ((sum Z - len g)^2) = (sum_h Z - |h| g)^2 + n E (Z - g)^2`; peeling and monotone/linear structure of `iterE` (monotonicity only on histories of length `|h| + n`). |
| 7 | `Formal.Stats.NoisyBisect.FinProb.exposure_bonferroni` | For `0 < M`, `0 < alpha`, `e : Fin M -> Omega -> Real` with `e j >= 0`, `P.E (e j) <= 1`: `P.E 1_{exists j, M/alpha <= e j} <= alpha`. |

(`FinProb.` abbreviates `Formal.Stats.NoisyBisect.FinProb.` in the lemma rows. The theorems in all rows except "6 (lemmas)" are listed in the catalogue (including the "1 (lemmas)" row: `Strategy.image_card_le`, `exists_bisect_strategy`); the lemmas of row "6 (lemmas)" are proved in the module but not listed in the catalogue.)

Removed: `bisect_query_lower` (interval halving `W / 2^(k+1) = (W / 2^k) / 2` and `2^k < N` as a hypothesis), `eprocess_sample_lb` (`n g >= c <-> n >= c / g`, division arithmetic with no e-process) and the earlier `exposure_bonferroni` (`M * (alpha / M) = alpha`, `1/alpha <= M/alpha`). The name `exposure_bonferroni` is reused for the probability statement of Result 7. `noisy_bisect_union` is reused for the probability statement of Result 2.

## Modelling assumptions taken as hypotheses

* Data are i.i.d. draws from a finite probability space (`iterE`); the null is the hypothesis `P.E Y = mu`.
* Stakes keep the wealth nonnegative (hypothesis) and, under the alternative, satisfy `|lam (Y - mu)| <= 1/2` (hypothesis).
* Query answers are noiseless.

## Not formalized

* Noisy binary search algorithms and their error analysis.
* Anytime-valid inequalities for the whole path (Ville): not re-proved in this module; a finite-horizon version exists in `Formal.Stats.Reliability`.
* Optimal stakes, adaptive stakes under the alternative, general (non-finite) probability spaces and filtrations.

## Trust

Kernel checking by Lean. The axiom audit of every theorem listed in the catalogue is generated in `formal/FormalTests/Axioms.lean` and checked with `python -m scripts.check_formalization`; only `propext`, `Classical.choice` and `Quot.sound` are permitted.
