# Formalization: correlated-portfolio-bounds

Module: `formal/Formal/Stats/PortfolioBounds.lean`; namespace `Solved.Stats.Portfolio`; Lean 4.34.1 with Mathlib. All statements are over finite types with real weights.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Solved.Stats.Portfolio.portfolioHit_monotone_and_submodular` | `μ ≥ 0` pointwise; `portfolioHit` is monotone and has diminishing returns. |
| 2 | `Solved.Stats.Portfolio.submodular_online_upper_bound` | `hmono`, `hsub` (monotone, submodular `f : Finset ι → ℝ`), any `S T`: `f T ≤ f S + Σ_{x∈T} marginalGain f S x`. No `f ∅` assumption, no `k`, no `M`. |
| 3 | `Solved.Stats.Portfolio.greedy_submodular_guarantee` | Monotone submodular `f`, `0 ≤ f ∅`, `0 < k`, `Sstar.card ≤ k`, `seq 0 = ∅`, and `∀ t < k, ∀ x ∈ Sstar, marginalGain f (seq t) x ≤ f (seq (t+1)) − f (seq t)` ⇒ both the `(1−(1−1/k)^k)` and `(1−e^{-1})` bounds on `f (seq k)`. |
| 4 | `Solved.Stats.Portfolio.dawson_sankoff_lower` | `μ ≥ 0` on a `Fintype`, every `m > 0`: `2S₁/(m+1) − 2S₂/(m(m+1)) ≤ portfolioHit`. |
| 5 | `Solved.Stats.Portfolio.dawson_sankoff_optimal_m` | `S₁ > 0`, `T ≥ 0`, `m > 0`: the bound expression at `m` is `≤` its value at `⌊T/S₁⌋₊+1`. |
| 6 | `Solved.Stats.Portfolio.chung_erdos_lower` | `S₁² ≤ F (S₁ + 2S₂)`. |
| 7 | `Solved.Stats.Portfolio.hunter_worsley_tree_upper` | `μ ≥ 0`; events `A : Fin (k+1) → Finset Ω`, `par : Fin k → Fin (k+1)` with `par r ≤ r.castSucc`; union mass `≤ Σ μ(A r) − Σ μ(A (par r) ∩ A r.succ)`. |
| 8 | `Solved.Stats.Portfolio.chain_union_upper` | The path case `par r = r.castSucc` (derived from 7). |
| 9 (upper) | `Solved.Stats.Portfolio.exchangeable_portfolio_upper` | Finite `μ`, `Q ≤ 1`, `0<p<1`, `ρ ≥ 0`, mean `p`, variance `ρp(1−p)`, `k ≥ 1`. |
| 9 (lower) | `Solved.Stats.Portfolio.exchangeable_portfolio_lower` | As above plus `0 ≤ Q`, `ρ ≤ 1`. |
| 10 | `Solved.Stats.Portfolio.exchangeable_bounds_attained` | For `0<p<1`, `0 ≤ ρ ≤ 1`: there exist `μ,Q : Bool → ℝ` (two separate laws) with the moment constraints, such that `∀ k ≥ 1` equality holds in the upper (resp. lower) envelope. The quantifier on `k` is inside the existential. |

## Modelling assumptions taken as hypotheses

- Results 2 and 3: `f` is assumed monotone submodular (proved for `portfolioHit` in result 1, not assumed for it); in 3 the greedy-step inequality `hgreedy` is a hypothesis.
- Result 9: the latent law `(μ, Q)` has the stated mean and variance (the definition of `p` and `ρ`).

## Not formalized

- Attainment (best possibility) of the Dawson–Sankoff and Hunter–Worsley bounds; that the maximum-weight spanning tree gives the smallest Hunter bound; that every tree admits a parent labelling (used only to interpret result 7).
- Extension of 9 to general probability measures on `[0,1]`.
- The literature statements (Kwerel; Boros–Prékopa) are cited, not proved.

## Trust

Kernel-checked Lean; the axiom audit in `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator. The checker rejects `sorry`, `admit`, `native_decide`, `axiom`.
