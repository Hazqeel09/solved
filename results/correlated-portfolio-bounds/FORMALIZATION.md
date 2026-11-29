# Formal statement correspondence

All three theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Stats/PortfolioBounds.lean`](../../formal/Formal/Stats/PortfolioBounds.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Discrete weighted hit-portfolio probability $F(S) = \sum_{\omega \in \bigcup_{i \in S} H_i} \mu(\omega)$ | `Solved.Stats.Portfolio.portfolioHit` |
| Theorem 1.1: monotonicity and submodularity (diminishing returns) of $F(S)$ | `Solved.Stats.Portfolio.portfolioHit_monotone_and_submodular` |
| Theorem 1.2: online data-dependent submodular upper certificate $f(S^\ast) \le f(S) + \sum_{e \in S^\ast} \Delta(e \mid S) \le f(S) + k M$ | `Solved.Stats.Portfolio.submodular_online_upper_bound` |
| Theorem 1.3: Nemhauser–Wolsey–Fisher greedy guarantees $(1 - (1 - 1/k)^k)\,f(S^\ast) \le f(S_k)$ and $(1 - e^{-1})\,f(S^\ast) \le f(S_k)$ | `Solved.Stats.Portfolio.greedy_submodular_guarantee` |
| Theorem 2.1: sharp Dawson–Sankoff (1967) lower bound $\frac{2}{m+1} S_1 - \frac{1}{m(m+1)}(2 S_2) \le F(S)$ | `Solved.Stats.Portfolio.dawson_sankoff_lower` |
| Theorem 2.2: Chung–Erdős (1952) second-moment lower bound $S_1^2 \le F(S)(S_1 + 2 S_2)$ | `Solved.Stats.Portfolio.chung_erdos_lower` |
| Theorem 2.3: Hunter–Worsley chain upper bound $\mu(\bigcup A_r) \le \sum \mu(A_r) - \sum \mu(A_r \cap A_{r+1})$ | `Solved.Stats.Portfolio.hunter_worsley_chain_upper` |
| Theorem 3a: sharp exchangeable upper envelope $1 - \mathbb{E}[(1-Q)^k] \le 1 - (1-p)(1-p(1-\rho))^{k-1}$ | `Solved.Stats.Portfolio.exchangeable_portfolio_upper` |
| Theorem 3b: sharp exchangeable lower envelope $\frac{p}{p+\rho(1-p)}(1 - (1-p)^k(1-\rho)^k) \le 1 - \mathbb{E}[(1-Q)^k]$ | `Solved.Stats.Portfolio.exchangeable_portfolio_lower` |
| Theorem 3c: universal $k$-independent two-point witnesses attaining both envelopes for all $k \ge 1$ | `Solved.Stats.Portfolio.exchangeable_bounds_attained` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Theorem 3 is proved for arbitrary finite-support latent-factor
distributions $(\Omega, \mu)$ on $[0, 1]$; extension to general Borel probability measures on
$[0, 1]$ follows immediately by integrating the same two pointwise Hermite quadratic inequalities
`lower_hermite_poly_nonneg` and `upper_hermite_poly_nonneg`. Decimal table values are verified in
Python.
