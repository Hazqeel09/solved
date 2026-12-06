# UCB1 pull counts on the good event, alpha-beta correctness on finite game trees, and two elementary bounds

## Setting

**Bandit part.** `K ≥ 1` arms with true means `μ_j`. A play sequence `A : ℕ → [K]` gives the arm played in round `t = 0, 1, …`. Write `n_j(t) = #{s < t : A_s = j}` and let `m_{j,s}` denote the empirical mean of arm `j` after `s` pulls (an arbitrary real function in the formalization).

* **UCB1 play** (`IsUCB1`): `A_t = t` for `t < K`, and for `t ≥ K` the arm `A_t` maximizes `m_{j,n_j(t)} + √(2 ln t / n_j(t))` over `j` (ties arbitrary).
* **Good event** (`GoodEvent`), a *hypothesis*: for all `t ≥ K`, all `j` and all `1 ≤ s ≤ t`, `|m_{j,s} − μ_j| ≤ √(2 ln t / s)`. Its probability is **not** treated here.
* `o` is an arm with `μ_j ≤ μ_o` for all `j`; `Δ_i = μ_o − μ_i`.

There is no search tree in this part. It is the bandit algorithm UCB1, not UCT.

**Game-tree part.** Uniform-depth finite trees: a depth-0 tree is a real leaf value; a depth-`d+1` tree is a list of depth-`d` trees (possibly empty). Values are in negamax form: `negamax(leaf) = v`, `negamax(node) = max_c (−negamax(c))` (`−∞` for an empty node), with values in the extended reals. `ab` is the fail-soft variant (Fishburn 1983) of Knuth and Moore's fail-hard procedure `F2` (which starts with `m = α`): it starts with `m = −∞`, and for each child `c` computes `t = −ab(c, −β, −max(α, m))`, sets `m ← max(m, t)`, and stops with `m` as soon as `m ≥ β`.

**Elementary parts.** `γ ∈ [0,1)`, `|r_t| ≤ R`; a verifier with true-positive rate `α > 0` and false-positive rate `β ≥ 0` applied to rollouts with base pass rate `p ∈ (0,1)`.

## Results

1. (Algebraic step of the UCB1 analysis; Auer–Cesa-Bianchi–Fischer 2002, proof of Thm 1.) For `c > 0`, `L ≥ 0`, `n_i > 0`, `Δ = μ* − μ_i > 0`, `μ* ≤ μ̂* + rad*`, `μ̂_i ≤ μ_i + c√(L/n_i)` and `4c²L/Δ² < n_i`: `μ̂_i + c√(L/n_i) < μ̂* + rad*`. `ucb_subopt_pull_cap`.
2. (UCB1, deterministic part of Auer et al. 2002 Thm 1.) If the play follows UCB1 and the good event holds, `μ_i < μ_o`, `K ≤ t < T` and `A_t = i`, then `n_i(t) ≤ 8 ln T / Δ_i²`. `ucb1_step_bound`.
3. Under the same hypotheses, for every `T ≥ 1`: `n_i(T) ≤ 8 ln T / Δ_i² + 1`. `ucb1_pull_count_good_event`.
4. Under the same hypotheses, `∑_{t<T} (μ_o − μ_{A_t}) ≤ ∑_{i: μ_i < μ_o} (8 ln T / Δ_i + Δ_i)`. `ucb1_regret_good_event` (uses the fiber identity `regret_fiber`).
5. (Pseudo-regret identity.) For `n_i ≥ 0`, `∑ n_i = T` and `μ_i ≤ μ*`: `Tμ* − ∑ n_i μ_i = ∑ n_i(μ* − μ_i) ≥ 0`. `ucb_regret_decomp`.
6. (Fail-soft window specification, which implies Knuth–Moore 1975 conditions (9), Section 2.) For every uniform-depth tree `t` and window `α < β` in the extended reals, with `v = negamax(t)` and `g = ab(t, α, β)`: `v ≤ α ⟹ v ≤ g ≤ α`; `α < v < β ⟹ g = v`; `β ≤ v ⟹ β ≤ g ≤ v`. `ab_spec`.
7. `ab(t, −∞, +∞) = negamax(t)`. `alphabeta_root`.
8. (Geometric series.) `|∑_{k<K} γ^{H+k} r_{H+k}| ≤ Rγ^H(1 − γ^K)/(1 − γ) ≤ Rγ^H/(1 − γ)`. `rollout_discount_tail`.
9. (Bayes' rule.) For `p ∈ (0,1)`, `α > 0`, `β ≥ 0`: `p < pα/(pα + (1−p)β) ⟺ β < α`. `verifier_bayes_lift`.

## Proofs

**1.** `μ̂_i + c√(L/n_i) ≤ μ_i + 2c√(L/n_i)`. From `4c²L/Δ² < n_i`, `4c²(L/n_i) < Δ²`, so `2c√(L/n_i) < Δ`, hence the left side is `< μ_i + Δ = μ* ≤ μ̂* + rad*`.

**2.** Suppose `8 ln T/Δ² < n_i(t)`. As `t < T`, `ln t ≤ ln T`, so `4·1²·(2 ln t)/Δ² < n_i(t)`. All counts are positive for `t ≥ K` (each arm was played once in the first `K` rounds). The good event at `(t, j = o, s = n_o(t))` gives `μ_o ≤ m_o + √(2 ln t/n_o)`, and at `(t, i, n_i(t))` gives `m_i ≤ μ_i + √(2 ln t/n_i)`. Result 1 with `c = 1`, `L = 2 ln t` yields `index_i(t) < index_o(t)`. This contradicts the greedy choice `A_t = i`.

**3.** Fix `T ≥ 1`, `B = 8 ln T/Δ² + 1 ≥ 1`. By induction on `t ≤ T`, `n_i(t) ≤ B`. For `t = 0` it is `0`. For the step `t → t+1 ≤ T`: if `A_t ≠ i` the count is unchanged. If `A_t = i` and `t < K`, then `n_i(t+1) ≤ 1 ≤ B` because the first `K` rounds play distinct arms. If `A_t = i` and `t ≥ K`, result 2 gives `n_i(t) ≤ 8 ln T/Δ²`, so `n_i(t+1) ≤ B`.

**4.** `∑_{t<T}(μ_o − μ_{A_t}) = ∑_i n_i(T)(μ_o − μ_i)` by grouping rounds by the arm played. Arms with `μ_i = μ_o` contribute `0`; for the others multiply result 3 by `Δ_i`.

**5.** `T = ∑ n_i`, so `Tμ* − ∑ n_i μ_i = ∑ n_i (μ* − μ_i)`, which is a sum of nonnegative terms.

**6.** Induction on the depth. For leaves `g = v` and the three clauses are immediate. For a node, the loop invariant is: if `m` satisfies the specification for the maximum `p` of the already processed child values (`Spec p α β m`) and `m < β`, then the loop result satisfies `Spec (max p r) α β g` where `r` is the maximum of the remaining child values. One step: with `a = max(α, m) < β`, the induction hypothesis for the child in the window `(−β, −a)` translates by negation into `Spec u a β t` for `u = −negamax(c)`, `t = −g_c`. A finite case analysis on the position of `p` relative to `(α, β)` and of `u` relative to `(a, β)` shows `Spec (max p u) α β (max m t)`. If `max m t ≥ β` the loop stops; then `β ≤ max p u`, and `Spec` for the full maximum follows. Otherwise the loop recurses with `m' = max m t < β`. The initial state is `p = m = −∞`, which satisfies `Spec` because `α < β`. See Knuth and Moore (1975), Section 2, for the fail-hard original.

**7.** `Spec(v, −∞, +∞, g)` forces `g = v`: if `v = −∞` then `v ≤ g ≤ −∞`; if `v = +∞` then `+∞ ≤ g ≤ v`; otherwise the middle clause applies.

**8.** `|γ^{H+k} r| ≤ γ^{H+k} R`; sum the geometric series, `∑_{k<K} γ^k = (1 − γ^K)/(1 − γ)`.

**9.** `pα/(pα + (1−p)β) > p ⟺ pα > p(pα + (1−p)β) ⟺ p(1−p)(α − β) > 0 ⟺ β < α`.

## Novelty and prior work

Known. Results 1–4 are the deterministic core of Auer, Cesa-Bianchi and Fischer (2002), Theorem 1; their theorem bounds the *expected* number of pulls by `8 ln n/Δ² + 1 + π²/3`; the additive `π²/3` comes from Hoeffding's inequality (1963) and a union bound, and bounds the expected number of interval failures, not the probability of the global good event used here. That probabilistic step is not formalized here. Result 6 is the fail-soft variant (Fishburn 1983) of the correctness conditions (9) of Knuth and Moore (1975, Section 2, pp. 297-298; proved there via invariant (11)), in negamax form on uniform-depth trees; result 7 is their (10). (Their Theorem 1, p. 305, is the best-case analysis and is not used.) Results 5, 8, 9 are textbook arithmetic. UCT (Kocsis and Szepesvári 2006) is cited as context only: nothing here formalizes tree search with bandit selection.

Searched (2026-12-06): the Crossref and arXiv title lookups for the cited papers; Mathlib (`grep` for UCB, bandit, alpha-beta, minimax: no matches); this repository's `formal/Formal`. No separate novelty claim is made.

## Verification

Lean: `formal/Formal/Stats/MCTSSearch.lean`. Python (`solved/mcts_search.py`, `tests/test_mcts_search.py`):

* UCB1 is simulated exactly on deterministic 0/1 reward tables (Bresenham sequences with prescribed means, plus fixed-seed random tables) and the pull counts and regret are compared with the bound of results 3 and 4, but only when the good event is certified by `mpmath.iv` interval arithmetic. A table for which the good event fails is checked to be rejected. The regret identity is checked against the per-round regret.
* Alpha-beta is compared with an independently written minimax (alternating max/min on sign-adjusted leaves) on 400 random uniform-depth trees including empty nodes, on 600 random windows (all three clauses of result 6), on windows with infinite endpoints, and exhaustively on 625 binary depth-2 trees; pruning is checked to visit fewer leaves on some trees.
* Rollout tails are compared with explicit finite sums; verifier lifts with explicit enumeration of the joint distribution of (pass, accept).

## Scope and limitations

* Not formalized: the probability of the good event, the expected-regret bound of Auer et al., the lower bound of Lai and Robbins, and any tree search with bandit selection (UCT) or its convergence.
* The alpha-beta result is for uniform-depth trees in negamax form; trees with leaves at different depths are not covered. Efficiency (the number of nodes visited) is not formalized.
* `m_{j,s}` is an arbitrary function: the theorems do not use that it is an average of rewards.
