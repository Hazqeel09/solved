# Statement correspondence: `mcts-uct-search-barriers`

Module: [MCTSSearch.lean](../../formal/Formal/Stats/MCTSSearch.lean), namespace `Formal.Stats.MCTSSearch`. Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.MCTSSearch.ucb_subopt_pull_cap` | reals `μstar μi μhatStar μhati radStar c L ni`; `0<c`, `0≤L`, `0<ni`, `0<μstar-μi`, `μstar ≤ μhatStar+radStar`, `μhati ≤ μi + c√(L/ni)`, `4c²L/(μstar-μi)² < ni` imply `μhati + c√(L/ni) < μhatStar + radStar`. |
| 2 | `Formal.Stats.MCTSSearch.ucb1_step_bound` | `IsUCB1 A m`, `GoodEvent μ m`, `μ i < μ o`, `K ≤ t < T`, `A t = i` imply `pulls A i t ≤ 8 ln T/(μ o − μ i)²`. (The statement does not require `o` to be optimal; the algebra only uses the good event at `o`.) |
| 3 | `Formal.Stats.MCTSSearch.ucb1_pull_count_good_event` | same hypotheses on `A, m, μ`, `μ i < μ o`, `1 ≤ T`: `pulls A i T ≤ 8 ln T/(μ o − μ i)² + 1`. |
| 4 | `Formal.Stats.MCTSSearch.ucb1_regret_good_event` | `IsUCB1`, `GoodEvent`, `∀ j, μ j ≤ μ o`, `1 ≤ T`: `∑_{t<T}(μ o − μ(A t)) ≤ ∑_{i : μ i < μ o}(8 ln T/(μ o − μ i) + (μ o − μ i))`. Uses `Formal.Stats.MCTSSearch.regret_fiber`. |
| 5 | `Formal.Stats.MCTSSearch.ucb_regret_decomp` | `n i ≥ 0`, `∑ n i = T`, `∀ i, μ i ≤ μstar`: the identity and nonnegativity. |
| 6 | `Formal.Stats.MCTSSearch.ab_spec` | for all `d`, trees `t : GT d`, `α < β : EReal`: `Spec (negamax d t) α β (ab d t α β)`, where `Spec` is the three-clause window specification (the fail-soft window specification, which implies Knuth-Moore conditions (9)). |
| 7 | `Formal.Stats.MCTSSearch.alphabeta_root` | `ab d t ⊥ ⊤ = negamax d t` (the root call; cf. Knuth-Moore (10) for the fail-hard procedure). |
| 8 | `Formal.Stats.MCTSSearch.rollout_discount_tail` | `0≤γ<1`, `0≤R`, `|r t|≤R`: the two inequalities, for all `H K`. |
| 9 | `Formal.Stats.MCTSSearch.verifier_bayes_lift` | `0<p<1`, `0<α`, `0≤β`: `p < pα/(pα+(1−p)β) ↔ β < α`. |

Supporting definitions: `pulls`, `ucbIndex`, `IsUCB1`, `GoodEvent`, `GT`, `negamax`, `abLoop`, `ab`, `Spec`; lemmas `pulls_succ`, `pulls_le`, `pulls_pos_of_init`, `pulls_le_one_of_init`, `inv_step`, `cut_spec`, `spec_of_neg`, `abLoop_spec`, `spec_bot`.

## Modelling assumptions taken as hypotheses

* The good event `GoodEvent μ m` (all confidence intervals hold at every round `t ≥ K`, count `1 ≤ s ≤ t`) is a hypothesis of results 2–4.
* The play sequence is assumed to follow UCB1 (`IsUCB1`), including the initial round-robin.
* The empirical mean `m` is an arbitrary function of `(arm, count)`.

## Not formalized

* The probability bound on the good event and the expected-regret theorem of Auer et al. (2002) (`π²/3` term).
* UCT and any search tree with bandit selection; convergence of UCT.
* Alpha-beta on trees whose leaves are at different depths; node-count (efficiency) statements. Tree values are in negamax form only; the equivalence with explicit min/max trees is not formalized (it is tested in Python).

## Trust

Kernel-checked. No `sorry`, `admit`, `native_decide` or added axioms; the axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
