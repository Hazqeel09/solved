# Statement Correspondence — `mcts-uct-search-barriers`

Formalized in [MCTSSearch.lean](../../formal/Formal/Stats/MCTSSearch.lean) under namespace `Formal.Stats.MCTSSearch`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (UCB pull cap) | `Formal.Stats.MCTSSearch.ucb_subopt_pull_cap` | Strict UCB separation once $4 c^2 L / \Delta^2 < n_i$. |
| Theorem 2 (Regret decomposition) | `Formal.Stats.MCTSSearch.ucb_regret_decomp` | Exact pseudo-regret identity $T\mu^* - \sum n_i\mu_i = \sum n_i(\mu^* - \mu_i) \ge 0$. |
| Theorem 3 (Alpha–beta soundness) | `Formal.Stats.MCTSSearch.alpha_beta_pruning_ok` | Exact MIN-node `inf'` and MAX-node `sup'` pruning cutoffs. |
| Theorem 4 (Discount rollout tail) | `Formal.Stats.MCTSSearch.rollout_discount_tail` | Finite- and infinite-horizon $R\gamma^H/(1 - \gamma)$ truncation bounds. |
| Theorem 5 (Verifier Bayes lift) | `Formal.Stats.MCTSSearch.verifier_bayes_lift` | Exact equivalence $p < p\alpha/(p\alpha + (1 - p)\beta) \iff \beta < \alpha$. |
