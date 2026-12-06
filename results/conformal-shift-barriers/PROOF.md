# Weighted conformal prediction under covariate shift: pooled coverage, triviality and effective-sample-size floors

## Setting

- `n ≥ 0`, scores `s : Fin (n+1) → ℝ`, weights `p : Fin (n+1) → ℝ` with `p_i ≥ 0` and `Σ p_i = 1`, level `α ∈ (0,1)`.
- The weighted quantile is `t* = min { s_m : Σ_{s_i ≤ s_m} p_i ≥ 1 − α }`. The pooled coverage is `Cov_p(t*) = Σ_{k : s_k ≤ t*} p_k`.
- Modelling point (not formalized). In weighted conformal prediction (Tibshirani, Barber, Candès, Ramdas 2019) the test index `K` of a weighted-exchangeable sample has law `p` given the unordered sample, so the true coverage probability is `E[Cov_p(t*)]`. The Lean theorems concern the pooled quantity `Cov_p(t*)` and the leave-one-out events; the identification with coverage probability is checked exactly by enumeration in the Python tests, not proved in Lean.
- Kish effective sample size `n_eff = 1 / Σ p_i²`; `χ²(p‖u) = (n+1) Σ (p_i − 1/(n+1))²`.
- `TV`, `KL` are the finite total variation and Kullback–Leibler divergences of `Formal.Stats.Divergence`.

## Results

1. (Tibshirani et al. 2019, Lemma 3 and Thm 2; Lei et al. 2018 for the upper bound.) `Formal.Stats.ConformalShift.wcp_coverage_sandwich`. For every `k`: `s_k ≤ t*` iff `Σ_{j≠k, s_j<s_k} p_j < 1 − α` (ties allowed). `Cov_p(t*) ≥ 1 − α`. If `s` is injective, `Cov_p(t*) < 1 − α + max_i p_i`; for `p ≡ 1/(n+1)` and injective `s`, `1 − α ≤ Cov < 1 − α + 1/(n+1)`.
2. (Elementary; the test point's atom at +∞ carries weight `p_k` in Tibshirani et al. 2019, Corollary 1 and eq. (8).) `Formal.Stats.ConformalShift.wcp_triviality_iff`. For a test index `k`, every candidate score `r ∈ ℝ` satisfies `Σ_{j≠k, s_j<r} p_j < 1 − α` iff `p_k > α`.
3. (Corrected; see Novelty.) `Formal.Stats.ConformalShift.wcp_ess_triviality_barrier`. For `n_eff = 1/Σp²`:
   (a) `1/n_eff ≤ max p_i ≤ 1/√n_eff`;
   (b) if `n_eff < 1/α` and `m = Σ_{p_i>α} p_i`, then `m ≥ F(α, n_eff) := (α + √(α² − 4α + 4/n_eff))/2`, the larger root of `m² − αm + α − 1/n_eff = 0`. Moreover `F ≥ (1 − α n_eff)/((1 − α) n_eff) > 0`, with strict inequality when `n_eff > 1` (both proved in Lean; equality at `n_eff = 1`, a point mass): the earlier linear floor is valid but weaker (equal only for a point mass);
   (c) if `n_eff ≥ 1/α²` then `p_i ≤ α` for all `i`.
4. `Formal.Stats.ConformalShift.wcp_triviality_floor_attained`. For `α ∈ (0,1)` and `j ∈ ℕ` with `α < 1 − jα` (the attainment condition: one atom strictly above `α`, the rest exactly `α`), the weights `extremalWeights α j = (1 − jα, α, …, α)` (j copies of `α`) satisfy `n_eff < 1/α` and `m = 1 − jα = F(α, n_eff)`. So `F` is attained at these parameter pairs; it is not claimed to be the exact minimum of `m` for every pair `(α, n_eff)`.
5. (Pinsker 1964, "Information and information stability of random variables and processes"; Bretagnolle–Huber 1979; Barber et al. 2023, Thm 2 for the TV mechanism.) `Formal.Stats.ConformalShift.wcp_weight_misspec_tv_kl`. If `t̂*` is the quantile computed from `p̂` (with `p_i ≠ 0 ⇒ p̂_i > 0`), then `Cov_p(t̂*) ≥ 1 − α − TV(p,p̂) ≥ 1 − α − √(KL(p‖p̂)/2)` and `≥ 1 − α − √(1 − e^{−KL(p‖p̂)})`.
6. (Kish 1965, "Survey sampling"; the identity is elementary.) `Formal.Stats.ConformalShift.wcp_ess_chi2_identity`. `n_eff(p) = (n+1)/(1 + χ²(p‖u))`, `1 ≤ n_eff ≤ n+1`, and `n_eff = n+1` iff `p` is uniform.

## Proofs

1. Let `c(r) = Σ_{s_i ≤ r} p_i`. By definition of `t*`, `c(t*) ≥ 1 − α` and `c(t) < 1 − α` for every score value `t < t*`; hence the strict mass `Σ_{s_i<t*} p_i < 1 − α`. If `s_k ≤ t*` then `{j : s_j < s_k} ⊆ {s_j < t*}`, giving the right-hand condition. Conversely if `s_k > t*` then `{s_j ≤ t*}` is contained in `{j ≠ k, s_j < s_k}`, whose mass is therefore `≥ c(t*) ≥ 1 − α`. The bound `Cov ≥ 1 − α` is `c(t*) ≥ 1 − α` (immediate from the definition). For injective `s`, `{s_k ≤ t*}` is `{s_k < t*} ∪ {k*}` with `s_{k*} = t*`, so `Cov = p_{k*} + Σ_{s<t*} p < p_{k*} + 1 − α ≤ 1 − α + max p`.
2. Taking `r` above all scores, the calibration mass is `1 − p_k`, so the condition for all `r` implies `1 − p_k < 1 − α`. Conversely the calibration mass is `≤ 1 − p_k < 1 − α` for every `r`.
3. (a) `Σp² ≤ max p · Σp = max p`, and `p_i² ≤ Σp²` gives `max p ≤ √(Σp²) = 1/√n_eff`. (c) `n_eff ≥ 1/α²` gives `p_i ≤ 1/√n_eff ≤ α`. (b) Write `T = {p_i > α}`, `S = Σp² = 1/n_eff`. On `T`, `p_i ≤ m` so `Σ_T p_i² ≤ m·Σ_T p_i = m²`. Off `T`, `p_i ≤ α` so `Σ_{T^c} p_i² ≤ α(1 − m)`. Thus `f(m) := m² − αm + α − S ≥ 0`. Since `S > α`, `m(m − α) ≥ S − α > 0` forces `m > α`. Then `(2m − α)² = 4f(m) + (α² − 4α + 4S) ≥ α² − 4α + 4S`, and `2m − α > 0`, so `2m − α ≥ √(α² − 4α + 4S)`. For the strict comparison with the linear floor `x = (S − α)/(1 − α)`: `f(x) = x² − x ≤ 0` since `0 < x ≤ 1`, so `x` lies between the roots, below `F`; for `S < 1` we have `x < 1`, so `f(x) < 0` and `x < F` strictly (for `x = 1`, i.e. a point mass, `F = x`).
4. With `m = 1 − jα > α`, `S = m² + jα²`, and `α² − 4α + 4S = (2m − α)²` (using `jα = 1 − m`), so `F = m`. `S > α` because `S − α = m(m − α) > 0` by the same identity.
5. The event `A = {s_k ≤ t̂*}` has `p̂(A) ≥ 1 − α` by the quantile definition of `t̂*`, and `p̂(A) − p(A) ≤ TV(p,p̂)` since the positive part of `p̂ − p` sums to `TV`. The two other floors follow from Pinsker `2TV² ≤ KL` and `TV² ≤ 1 − e^{−KL}` (both in `Divergence.lean`).
6. `1 + χ² = (n+1) Σp²` by expanding the square and using `Σp = 1`. The bounds follow from `Σp² ≤ 1` and `χ² ≥ 0`; `χ² = 0` iff `p_i = 1/(n+1)` for all `i`.

## Novelty and prior work

- Results 1, 2, 5 and 6 are known mechanisms (references above); the entry formalizes them for the pooled finite setting. Result 5 is the single-quantile pooled analogue of the total-variation coverage gap of Barber et al. 2023, not their theorem for non-exchangeable data.
- Results 3(b) and 4: the earlier version of this entry claimed the linear floor `(1 − α n_eff)/((1 − α) n_eff)` was "sharp". That was wrong: with `α = 0.1`, `n_eff = 5` the linear floor is `1/9 ≈ 0.111` while every weight vector has `m ≥ 0.370`. The quadratic floor `F` replaces it, and is attained on the family in Result 4. The argument is elementary. Search record (2026-12-06): web searches for weighted conformal prediction with effective sample size, infinite or trivial prediction sets, and a weight-versus-alpha condition (found only qualitative statements, e.g. arXiv 2405.06479 noting infinite intervals become likelier as covariate overlap decreases, and Kish-ESS used descriptively in 2603.23205 and 2609.11401); a web search for Lean/Mathlib/GitHub formalizations of weighted conformal coverage (none found; one 2026 paper takes the weighted-conformal transfer inequality as a premise); a grep of Mathlib for Kish/effective sample size/conformal prediction (only unrelated conformal-geometry files). No earlier quantitative floor found; the search may be incomplete. Novelty is marked "mixed": formalization of known results, plus an elementary correction and a small attainment statement.
- The 2019 weighted conformal paper does not appear to state the floor; the search was shallow and no claim of priority is made.

## Verification

- Lean: `Formal.Stats.ConformalShift` (imports `Formal.Stats.Divergence`).
- Python (`solved/conformal_shift.py`, `tests/test_conformal_shift.py`, exact `Fraction` arithmetic):
  - the exact coverage probability of weighted conformal prediction under covariate shift on a finite covariate space, by enumeration of all samples, is `≥ 1 − α`, and equals the expectation of the pooled `Cov_p(t*)` under the weighted-exchangeable law;
  - leave-one-out equivalence and triviality iff, by brute force over random instances with ties;
  - the floor `F` checked for every weight vector with denominator 24 on up to 5 atoms, with equality exactly on the extremal family, and the counterexample to the old linear floor;
  - TV floor on random instances; Pinsker and Bretagnolle–Huber floors as float sanity checks only.

## Scope and limitations

- Not formalized: the identification of `E[Cov_p(t*)]` with coverage probability under weighted exchangeability, and any statement about the unpooled (test point at +∞) quantile beyond the leave-one-out event.
- The floor `F` is attained only for the parameter pairs of Result 4; for other `(α, n_eff)` the true minimum of `m` may be larger.
- Result 5 assumes the weights `p̂` are used as the pooled weights; estimation error of `p̂` is not modelled.
