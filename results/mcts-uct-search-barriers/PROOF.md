# UCB1 / UCT Pull Ceilings, Regret Decomposition, Alpha–Beta Soundness, and Verifier Bayes Lift

## Problem Statement

Establish five exact tree-search, bandit-exploration, and verifier-reranking theorems:

1. **UCB1 / UCT Suboptimal-Arm Deterministic Pull Ceiling.** Under confidence bounds $\mu^* \le \hat\mu^* + \mathrm{rad}^*$ and $\hat\mu_i \le \mu_i + c\sqrt{L/n_i}$ with gap $\Delta = \mu^* - \mu_i > 0$, arm $i$'s UCB index drops strictly below the optimal arm's UCB index once $n_i > 4 c^2 L/\Delta^2$.
2. **Exact Bandit Pseudo-Regret Decomposition.** For pull counts $n_i \ge 0$ summing to $T$ and means $\mu_i \le \mu^*$, $T\mu^* - \sum_i n_i \mu_i = \sum_i n_i(\mu^* - \mu_i) \ge 0$.
3. **Alpha–Beta Pruning Exact Minimax Soundness.** At a MIN node, any single child $v_j \le \alpha$ certifies $\min_i v_i \le \alpha$; dually, at a MAX node, any child $v_j \ge \beta$ certifies $\max_i v_i \ge \beta$.
4. **Discounted Rollout Depth-$H$ Truncation Tail Bound.** For $\gamma \in [0, 1)$ and $|r_t| \le R$, truncating at depth $H$ incurs tail error $\le R\gamma^H(1 - \gamma^K)/(1 - \gamma) \le R\gamma^H/(1 - \gamma)$.
5. **Imperfect Search Verifier Bayes Posterior Lift.** Posterior precision $p\alpha/(p\alpha + (1 - p)\beta)$ strictly beats base pass rate $p \in (0, 1)$ if and only if $\beta < \alpha$.

## Literature Context

- P. Auer, N. Cesa-Bianchi, and P. Fischer (2002), *Finite-time Analysis of the Multiarmed Bandit Problem*, Machine Learning 47(2–3):235–256, <https://doi.org/10.1023/A:1013689704352>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [MCTSSearch.lean](../../formal/Formal/Stats/MCTSSearch.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [mcts_search.py](../../solved/mcts_search.py); tests: [test_mcts_search.py](../../tests/test_mcts_search.py).
