# Hit-probability bounds for correlated portfolios: submodular certificates, pairwise union bounds, and an exchangeable moment envelope

## Setting

- `(Ω, μ)` is a finite probability space (`μ ≥ 0`, `Σ μ = 1`; for the union bounds only `μ ≥ 0` is used). `H : ι → Finset Ω` are events and `F(S) = μ(⋃_{i∈S} H_i)` for finite `S ⊆ ι`.
- `N(ω) = |{i ∈ S : ω ∈ H_i}|`, `S₁ = Σ_{i∈S} μ(H_i) = E[N]`, `T := 2S₂ = Σ_{i≠j∈S} μ(H_i ∩ H_j) = E[N(N−1)]`.
- Exchangeable model (a de Finetti latent-factor model): a finite latent distribution `Q : Ω → [0,1]`; given `ω` the `k` candidates hit independently with probability `Q(ω)`. Parameters `p = E[Q] ∈ (0,1)` and `ρ ∈ [0,1]` defined by `Var(Q) = ρ p(1−p)` (so `ρ` is the pairwise correlation of two candidate hit indicators). The hit probability is `1 − E[(1−Q)^k]`. **Modelling assumption:** the envelope is a statement about this class of finite latent distributions; it does not describe other dependence structures.

## Results

1. (Monotone submodularity; Nemhauser–Wolsey–Fisher 1978; coverage functions are standard examples) For `μ ≥ 0`, `F` is monotone and submodular. Lean: `Solved.Stats.Portfolio.portfolioHit_monotone_and_submodular`.
2. (Online certificate; Minoux 1978, Leskovec et al. 2007) For monotone submodular `f` (no assumption on `f(∅)`) and any finite `S`, `T`: `f(T) ≤ f(S) + Σ_{e∈T}(f(S∪{e}) − f(S))`. (A `kM` clause with `M` a cap on the gains is *not* part of this result: it needs `M ≥ 0` or `T` non-empty and is not claimed. For a monotone `f` the gains are `≥ 0`, so for `|T| ≤ k` the sum is at most the sum of the `k` largest gains; the Python helper uses that step, which is not in Lean.) Lean: `Solved.Stats.Portfolio.submodular_online_upper_bound`.
3. (Greedy guarantee; Nemhauser–Wolsey–Fisher 1978) For monotone submodular `f` with `f(∅) ≥ 0`, `k ≥ 1`, `|S*| ≤ k`, and a sequence `S₀=∅, S₁, …, S_k` such that for every `t<k` and `x ∈ S*`, `f(S_t∪{x}) − f(S_t) ≤ f(S_{t+1}) − f(S_t)` (each step gains at least as much as any element of `S*`; greedy selection satisfies this): `(1−(1−1/k)^k) f(S*) ≤ f(S_k)` and `(1−e^{-1}) f(S*) ≤ f(S_k)`. Lean: `Solved.Stats.Portfolio.greedy_submodular_guarantee`.
4. (Dawson–Sankoff 1967) For every integer `m ≥ 1`: `2S₁/(m+1) − T/(m(m+1)) ≤ F(S)`. Lean: `Solved.Stats.Portfolio.dawson_sankoff_lower`.
5. (Optimal `m`, elementary) If `S₁ > 0`, `T ≥ 0` and `m* = ⌊T/S₁⌋ + 1`, then the left side of 4 at any integer `m ≥ 1` is at most its value at `m*`. (It ties with `m*−1` exactly when `T/S₁` is an integer.) Lean: `Solved.Stats.Portfolio.dawson_sankoff_optimal_m`.
6. (Chung–Erdős 1952) `S₁² ≤ F(S)(S₁ + T)`. Lean: `Solved.Stats.Portfolio.chung_erdos_lower`.
7. (Hunter 1976; Worsley 1982: spanning-tree bound, parent-function form) For events `A₀,…,A_k` and `par : Fin k → Fin (k+1)` with `par r ≤ r` (the edges `{par r, r+1}` form a spanning tree on `0..k`; every tree admits such a labelling): `μ(⋃ A_r) ≤ Σ_r μ(A_r) − Σ_{r<k} μ(A_{par r} ∩ A_{r+1})`. Lean: `Solved.Stats.Portfolio.hunter_worsley_tree_upper`.
8. (Path special case of 7; formerly named "Hunter–Worsley") the same with `par r = r`, i.e. the path `0−1−…−k`. Lean: `Solved.Stats.Portfolio.chain_union_upper`. It is one tree, not the optimised bound.
9. (Exchangeable envelope; new closed form for a classical two-moment problem, see Novelty) For `Q : Ω → [0,1]`, `E[Q]=p∈(0,1)`, `Var Q = ρp(1−p)`, `ρ ∈ [0,1]`, `k ≥ 1`:
   - upper: `1 − E[(1−Q)^k] ≤ 1 − (1−p)(1−p(1−ρ))^{k−1}` (needs only `Q ≤ 1`, `ρ ≥ 0`). Lean: `Solved.Stats.Portfolio.exchangeable_portfolio_upper`.
   - lower: `p/(p+ρ(1−p)) · (1 − (1−p)^k(1−ρ)^k) ≤ 1 − E[(1−Q)^k]`. Lean: `Solved.Stats.Portfolio.exchangeable_portfolio_lower`.
10. (Attainment, with `k`-independent witnesses) For every `p ∈ (0,1)`, `ρ ∈ [0,1]` there is a two-point law `(μ,Q)` on `Bool` with mean `p`, variance `ρp(1−p)`, such that for **all** `k ≥ 1` the upper bound in 9 holds with equality; and a second two-point law with the same moments for which the lower bound holds with equality for all `k ≥ 1`. The witnesses are chosen before `k`. Lean: `Solved.Stats.Portfolio.exchangeable_bounds_attained`. Hence 9 is best possible over finite latent laws with the given `(p, ρ)`, for each `k`.

## Proofs

**1.** For `S ⊆ T`, `H_e \ ⋃_T H ⊆ H_e \ ⋃_S H`; summing `μ ≥ 0` gives diminishing returns, monotonicity is `⋃_S ⊆ ⋃_T`.

**2.** Telescoping over the elements of `T` and submodularity give `f(S ∪ T) − f(S) ≤ Σ_{e∈T}(f(S∪{e}) − f(S))`; monotonicity gives `f(T) ≤ f(S∪T)`.

**3.** At step `t`, `f(S_{t+1}) − f(S_t) ≥ (f(S*) − f(S_t))/k` by 2 with `S = S_t`, `T = S*` (so `f(S*) ≤ f(S_t) + Σ_{x∈S*} gain ≤ f(S_t) + k(f(S_{t+1}) − f(S_t))`, using, for non-empty `S*`, `f(S_{t+1}) − f(S_t) ≥ f(S_t∪{x}) − f(S_t) ≥ 0` for any `x ∈ S*` (the hypothesis on the step, then monotonicity of `f`; no nesting of the `S_t` is assumed) and `|S*| ≤ k`; the case `S* = ∅` is covered by the Lean proof and not argued here); hence `f(S*) − f(S_{t+1}) ≤ (1−1/k)(f(S*) − f(S_t))`, so `f(S*) − f(S_k) ≤ (1−1/k)^k f(S*)`; and `1−1/k ≤ e^{-1/k}`. (Nemhauser–Wolsey–Fisher 1978.)

**4.** `N` is an integer so `(N−m)(N−m−1) ≥ 0`, i.e. `2mN − N(N−1) ≤ m(m+1)·1_{N≥1}` (both sides vanish at `N=0`). Multiply by `μ(ω)`, sum, and use `E[N]=S₁`, `E[N(N−1)]=T` (double counting) and divide by `m(m+1)`. (Dawson–Sankoff 1967.)

**5.** Let `g(m) = (2m − x)/(m(m+1))`, `x = T/S₁`, so the bound is `S₁ g(m)`. With `n = m*` we have `n−1 ≤ x < n` and `g(n) − g(m)` has the sign of `(n−m)(x(n+m+1) − 2nm)`·(positive). If `m<n`: `x ≥ n−1` gives `x(n+m+1) − 2nm ≥ n² − nm − m − 1 ≥ 0` because `m ≤ n−1`. If `m > n`: `x < n` gives `x(n+m+1) − 2nm < n(n−m+1) ≤ 0`. So `g(m) ≤ g(n)`.

**6.** By Cauchy–Schwarz on `⋃H` with `√μ` and `√μ·N`: `S₁² = (Σ μ N)² ≤ F · Σ μ N²`, and `N² = N + N(N−1)`. (Chung–Erdős 1952.)

**7.** Induct on `k`. Let `U = ⋃_{r<k} A_r`, `B = A_k`. Then `μ(U∪B) = μ(U) + μ(B) − μ(U∩B)`. The parent `A_{par(k−1)}` is one of the earlier sets, so `A_{par} ∩ B ⊆ U ∩ B` and `μ(A_{par}∩B) ≤ μ(U∩B)`. Apply the induction hypothesis to `A₀..A_{k−1}` with the parent function restricted to the first `k−1` edges. Hunter 1976 and Worsley 1982 obtain the bound with the best tree being a maximum-weight spanning tree for weights `μ(A_i∩A_j)`. **8** is the instance `par r = r`.

**9.** Put `X = 1−Q ∈ [0,1]`, `m = 1−p`, `E[X]=m`, `E[X²] = m·x₁` with `x₁ = 1 − p(1−ρ)`. `k=1`: both sides equal `p`. `k ≥ 2`:
- Upper: convexity of `x^{k−1}` gives `x^{k−1} ≥ (k−1)x₁^{k−2}x − (k−2)x₁^{k−1}` for `x ≥ 0`; multiply by `x ≥ 0`: `x^k ≥ (k−1)x₁^{k−2}x² − (k−2)x₁^{k−1}x`. Taking expectations gives `E[X^k] ≥ m x₁^{k−1}`.
- Lower: with `x₀ = (1−p)(1−ρ)`, `x^k − x₀^k − kx₀^{k−1}(x−x₀) = (x−x₀)² g_k(x)` where `g_k(x) = Σ_{i=0}^{k−2}(k−1−i)x^i x₀^{k−2−i}` has non-negative coefficients, so `g_k(x) ≤ g_k(1)` on `[0,1]`. Hence `x^k ≤ x₀^k + kx₀^{k−1}(x−x₀) + c(x−x₀)²` with `c = g_k(1)`. Take expectations with `E[X−x₀] = ρ(1−p)` and `E[(X−x₀)²] = ρ(1−p)(1−x₀)`, giving `E[X^k] ≤ ρ(1−p)/(p+ρ(1−p)) + p/(p+ρ(1−p))·x₀^k`.

**10.** Upper witness: `Q = 1` with probability `pρ/(1−p(1−ρ))`, `Q = p(1−ρ)` with the remaining probability `(1−p)/(1−p(1−ρ))`. Lower witness: `Q = 0` with probability `ρ(1−p)/(p+ρ(1−p))`, `Q = 1−(1−p)(1−ρ)` otherwise. Substitution (done in Lean over `ℝ`) verifies the moments, `Q∈[0,1]`, and equality for each `k ≥ 1`. The laws do not involve `k`.

## Novelty and prior work

- Results 1–8 are classical (sources above). Result 5 (the maximising `m`) is the usual choice of `m` in the Dawson–Sankoff bound (not re-checked against the original text); the Lean proof is an elementary self-contained one. The attainment of the Dawson–Sankoff bound (best possible given `S₁,S₂`) is classical (Kwerel 1975; Boros–Prékopa 1989; titles verified via Crossref, the attainment statements themselves were not re-read) and is **not** formalized here; the Python module constructs the extremal hit-count law and tests it.
- Result 9 and 10 solve a two-moment problem (Chebyshev system `{1,x,x²,x^k}` on `[0,1]`; Karlin–Studden 1966; Krein–Nudelman 1977). Search on 2026-12-06 (web search, standard mode: exchangeable Bernoulli union bounds with intraclass correlation; Kwerel/Prékopa/Dawson–Sankoff sharpness) found Zaigraev–Kaniovski-type LP treatments of exchangeable Bernoulli laws with prescribed correlations and Ramachandra–Natarajan (pairwise independence), but no earlier treatment of this exact closed form in `(p, ρ, k)`; the search may be incomplete. Novelty is therefore recorded as "mixed": the method is classical, the closed form is the entry's own derivation and may be known.
- Mathlib: no coverage-submodularity, Dawson–Sankoff or Hunter statements were found.

## Verification

Lean: `formal/Formal/Stats/PortfolioBounds.lean` (namespace `Solved.Stats.Portfolio`). Python (`solved/portfolio_bounds.py`, exact `Fraction`), tests `tests/test_correlated_portfolio_bounds.py`: witnesses attain the envelope for several `k`; the envelope is checked against a first-principles enumeration of the space `latent atom × {0,1}^k`; the union bounds are checked against all non-empty subsets; Hunter's bound is checked against all spanning trees (Prüfer enumeration, Cayley count) and Kruskal's tree attains their minimum; the optimal `m` is checked by brute force over `m`; the Dawson–Sankoff bound is checked to be attained by an explicitly built extremal hit family; greedy values are compared to brute-force optima.

## Scope and limitations

- Latent laws are finite; extension to general Borel laws on `[0,1]` is by integrating the same pointwise inequalities but is not formalized.
- Attainment of the Dawson–Sankoff and Hunter bounds is not formalized. The statement "sharp" is claimed only for 9 (via 10) and for 5 (maximality over `m`).
- The numerical decimal table is not in the manuscript any more; values are exact rationals in the tests.
- Chung–Erdős and Dawson–Sankoff are compared only as lower bounds on the union probability.

## References

- Chung, Erdős, *On the application of the Borel–Cantelli lemma*, Trans. AMS 72 (1952). doi:10.1090/S0002-9947-1952-0045327-5
- Dawson, Sankoff, *An inequality for probabilities*, Proc. AMS 18 (1967). doi:10.1090/S0002-9939-1967-0211424-0
- Hunter, *An upper bound for the probability of a union*, J. Appl. Probab. 13 (1976). doi:10.2307/3212481
- Worsley, *An improved Bonferroni inequality and applications*, Biometrika 69 (1982). doi:10.1093/biomet/69.2.297
- Nemhauser, Wolsey, Fisher, *An analysis of approximations for maximizing submodular set functions—I*, Math. Program. 14 (1978). doi:10.1007/BF01588971
- Minoux, *Accelerated greedy algorithms for maximizing submodular set functions* (1978). doi:10.1007/BFb0006528
- Leskovec et al., *Cost-effective outbreak detection in networks*, KDD 2007. doi:10.1145/1281192.1281239
- Karlin, Studden, *Tchebycheff Systems*, 1966; Krein, Nudelman, *The Markov Moment Problem and Extremal Problems*, 1977.
- Kwerel, *Most Stringent Bounds on Aggregated Probabilities of Partially Specified Dependent Probability Systems*, J. Amer. Statist. Assoc. 70 (1975). doi:10.1080/01621459.1975.10479893
- Boros, Prékopa, *Closed Form Two-Sided Bounds for Probabilities that At Least r and Exactly r Out of n Events Occur*, Math. Oper. Res. 14 (1989). doi:10.1287/moor.14.2.317
