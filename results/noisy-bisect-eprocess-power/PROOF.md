# Noiseless search, betting test martingales on finite spaces, growth-rate sample sizes and e-value peeking costs

## Setting

* **Search.** A *strategy with `k` queries* is a binary decision tree of depth `k`: internal nodes are yes/no queries `N -> Bool`, leaves are guesses. The oracle answers truthfully (no noise).
* **Finite probability space** `P = (Omega, w)`: `Omega` finite, weights `w >= 0` with sum `1`; `E f = sum w f`.
* **I.i.d. sampling and histories.** `iterE n h F` is the expectation of `F` over all extensions of the history `h` (a list, newest first) by `n` independent draws from `P`.
* **Betting wealth (a test martingale when `E Y = mu`).** For `Y : Omega -> R`, a null mean `mu`, and a predictable stake `b(h)` (a function of the past), `K([]) = 1` and `K(omega :: h) = K(h) (1 + b(h) (Y(omega) - mu))`. Nonnegativity of every factor is a hypothesis where used.
* **Null and alternative.** Under the null `E Y = mu`. For power, `P` is an arbitrary law of `Y` (the alternative) with `delta = E Y - mu`, `V = E (Y - mu)^2`, and a constant stake `lam` with `|lam (Y - mu)| <= 1/2` everywhere (so `1 + lam (Y - mu) >= 1/2 > 0`).
* "Rejection at level `alpha`" means `K >= 1 / alpha`.

## Results

1. **Noiseless search is tight.** For naturals `k`, `N`: there is a `k`-query strategy identifying every `x < N` iff `N <= 2^k`. (Information-theoretic bound and bisection.) Lean: `bisect_query_tight` (with `Strategy.image_card_le`, `exists_bisect_strategy`).
2. **Union bound and step-error allocation.** For events `A_i` on a finite probability space, `P(exists i, A_i) <= sum_i P(A_i)`. If `k >= 1` and each `P(A_i) <= delta / k`, then `P(exists i, A_i) <= delta`. Lean: `FinProb.union_bound`, `FinProb.noisy_bisect_union`. This is only the allocation step used in noisy-search analyses; no noisy-search algorithm is analysed.
3. **Elementary inequality.** `u - u^2 <= log(1 + u)` for every real `u >= -1/2`. Lean: `log_wealth_quad_lb`.
4. **Martingale and level-`alpha` test.** If `E Y = mu` then for every stake, `n` and history `h`: `iterE n h K = K h`; in particular `E K_n = 1`. If every factor is nonnegative, `P(K_n >= 1/alpha) <= alpha` for every `alpha > 0` and `n`. Lean: `FinProb.iterE_wealth`, `FinProb.wealth_nonneg`, `FinProb.wealth_markov`. (Anytime-valid control of `sup_n K_n` is Ville's inequality; it is proved for finite horizons in `formal/Formal/Stats/Reliability.lean` and not re-proved here.)
5. **Growth rate and sample size (expected log wealth).** In the alternative setting: `E log K_n >= n (lam delta - lam^2 V)` for all `n`; and if `g = lam delta - lam^2 V > 0` and `n >= log(1/alpha) / g`, then `E log K_n >= log(1/alpha)`. Lean: `FinProb.expected_log_wealth_ge`, `FinProb.sample_size_expected_log`. This is a statement about the mean of `log K_n`, not about the probability of rejection.
6. **Probability of rejection (Chebyshev).** With the proxy `Z = lam (Y - mu) - lam^2 (Y - mu)^2`, `g = E Z = lam delta - lam^2 V` and `v = E (Z - g)^2`: if `log(1/alpha) < n g`, then `P(K_n < 1/alpha) <= n v / (n g - log(1/alpha))^2`. Lean: `FinProb.power_chebyshev`, `FinProb.E_growthProxy`.
7. **Cost of `M` peeks with e-variables (Bonferroni).** For `M >= 1` nonnegative e-variables `e_j` (`E e_j <= 1`, arbitrary dependence) and `alpha > 0`: `P(exists j, e_j >= M / alpha) <= alpha`. Lean: `FinProb.exposure_bonferroni`. The threshold `1/alpha` would only give `M alpha` by the same argument.

## Proofs

**1.** (=>) A strategy's run is a function `x -> guess`; by induction on the tree its image over any finite set has at most `2^k` elements (an internal node sends each `x` to the image of one of two subtrees). If it identifies every `x < N`, its image on `{0, ..., N-1}` is that set, so `N <= 2^k`. (<=) By induction on `k`, a strategy for the window `[lo, lo + 2^k)` asks "`x >= lo + 2^(k-1)`?" and recurses.

**2.** `1_{exists i, A_i} <= sum_i 1_{A_i}` pointwise; take expectations and exchange the finite sums. Then `sum_i P(A_i) <= k (delta / k) = delta`.

**3.** `f(t) = log(1 + t) - t + t^2` has `f(0) = 0` and `f'(t) = t (2t + 1) / (1 + t)`, which is `<= 0` on `[-1/2, 0]` and `>= 0` on `[0, infinity)`; so `f >= 0` on `[-1/2, infinity)`.

**4.** (Martingale) `sum_omega w(omega) K(omega :: h) = K(h) (sum w + b(h) (sum w Y - mu sum w)) = K(h)` since `sum w = 1`, `E Y = mu`. By `iterE (n+1) h F = iterE n h (h' -> sum_omega w F(omega :: h'))` and induction on `n`, `iterE n h K = K h`. (Level `alpha`) `1{K >= 1/alpha} <= alpha K` pointwise (`K >= 0`); monotonicity and linearity of `iterE` give `<= alpha iterE n [] K = alpha K([]) = alpha`.

**5.** With constant stake and positive factors, `log K(h) = sum_i log(1 + lam (Y_i - mu))` (induction). By Result 3 each term is `>= Z_i = u_i - u_i^2` with `u_i = lam (Y_i - mu)`. The expected sum of `n` i.i.d. terms is `n E Z` (lemma `iterE_sum`, induction on `n`), and `E Z = lam delta - lam^2 V` by linearity. The sample-size statement is `n g >= log(1/alpha)`.

**6.** Pathwise `log K >= sum Z`, so `K < 1/alpha` implies `sum Z < log(1/alpha)`, i.e. `n g - sum Z > d := n g - log(1/alpha) > 0` and `(sum Z - n g)^2 > d^2` on histories of length `n`. Hence `1{K < 1/alpha} <= (sum Z - len * g)^2 / d^2` on histories of length `n`. Lemma `iterE_second_moment`: `iterE n h (sum Z - len g)^2 = (current deviation)^2 + n v` (induction on `n`, using `E (Z - g) = 0`). Evaluate at `h = []`.

**7.** If some `e_j >= M / alpha` then `1 <= (alpha / M) e_j <= (alpha / M) sum_j e_j` (all `e_j >= 0`), so `1{exists j, e_j >= M/alpha} <= (alpha / M) sum_j e_j` pointwise; taking expectations gives `<= (alpha / M) sum_j E e_j <= alpha`.

## Novelty and prior work

Known; the entry is a formalization and re-derivation on finite spaces. Sources: Ville (1939, *Etude critique de la notion de collectif*) for the maximal inequality for nonnegative martingales; Ramdas, Grunwald, Vovk and Shafer (2023, Statist. Sci. 38(4), "Game-theoretic statistics and safe anytime-valid inference"); Grunwald, de Heide and Koolen (2024, J. R. Stat. Soc. B 86(5), "Safe testing") for e-values and test martingales; Waudby-Smith and Ramdas (2024, J. R. Stat. Soc. B 86(1), "Estimating means of bounded random variables by betting") for betting test martingales and their growth. The earlier attribution of the inequality `log(1+u) >= u - u^2` to Fan-Grama-Liu and to "Safe testing" is **removed**: it was not verified, and "Safe testing" (doi:10.1093/jrsssb/qkae011) is by Grunwald, de Heide and Koolen. The inequality is elementary calculus (Result 3). Noisy binary search is background (Karp-Kleinberg, SODA 2007); no result about noisy search is proved or cited as proved. The Chebyshev-type sample-size statement (Result 6) is a routine argument for a constant-stake bet and no claim of optimality of `lam` or of the rate is made.

Search record (2026-12-06): grep of the pinned Mathlib tree for "e-process", "Ville", "test martingale" (no relevant results). GitHub code search for Lean files found existing formalizations of Ville's inequality and e-processes in third-party repositories (`LeanMachineLearning/LMLExplore`, `Jiyuan-Tan/CausalSmith`, `facebookresearch/atlas-lean`; seen via search snippets only, not reviewed), and Ville's inequality for finite horizons is already in this repository (`formal/Formal/Stats/Reliability.lean`). arXiv and Scholar-style searches were limited to confirming the bibliographic data above; the search may be incomplete.

## Verification

Lean module `formal/Formal/Stats/NoisyBisect.lean` (self-contained, imports Mathlib only). Python (`solved/noisy_bisect.py`, `tests/test_noisy_bisect.py`): the optimal worst-case query count is computed by dynamic programming over all splits and compared with `ceil(log2 n)` for `n <= 40`; `E K_n = 1` is verified exactly (`Fraction`) by enumerating **every** history for Bernoulli and 3-point laws, constant and history-dependent stakes, `n <= 5`; `P(K_n >= 1/alpha) <= alpha` is checked exactly, including an instance with equality; expected log wealth is enumerated with `mpmath.iv` and compared with `n (lam delta - lam^2 V)`; the Chebyshev bound is compared with the exact failure probability from enumeration for `n <= 11`, including cases where the bound is below 1; sample sizes are certified with interval arithmetic; the e-value family bound is checked exactly on 300 random finite spaces and families, with a construction attaining `alpha` at threshold `M/alpha` and one showing that the threshold `1/alpha` gives `M alpha`.

## Scope and limitations

* No noisy search: queries are noiseless. The "union bound" is only the finite-space inequality.
* Remark (not formalized): if `g > 0`, `0 < alpha < 1` and `n >= 2 log(1/alpha)/g`, then `n g - log(1/alpha) >= n g/2` and the bound of Result 6 is at most `4 v/(n g^2)`, which tends to `0` as `n` grows.
* Power is expressed through the growth rate of `log K_n` for a **constant** stake and the Chebyshev bound of Result 6, on finite spaces and i.i.d. data. No optimality, no adaptive stakes under the alternative, no non-i.i.d. data and no continuous distributions are covered.
* Result 4 states the type-I bound at a fixed time; the anytime-valid statement is Ville's inequality (cited, proved elsewhere in the repository).
* `E[Y]` is the finite-space mean; measure-theoretic e-processes (general filtrations, stopping times) are not formalized here.
