# Formalization Notes: `mirror-descent-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/MirrorDescent.lean`](../../formal/Formal/Stats/MirrorDescent.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.MirrorDescent.bregman_three_point_id` | Exact Bregman divergence three-point identity in any real inner product space. |
| `Formal.Stats.MirrorDescent.hoeffding_bounded_mgf` | First-principles Hoeffding's Lemma $\sum_i p_i e^{s(x_i - \mu)} \le e^{s^2 / 8}$ for distributions on $[0, 1]$. |
| `Formal.Stats.MirrorDescent.hedge_exp_weights_regret` | Freund–Schapire (1997) exact Hedge regret bound $(\ln K)/\eta + \eta T / 8$ over $T$ rounds. |
| `Formal.Stats.MirrorDescent.kl_mirror_step_opt` | Exact Gibbs-step optimality and KL excess identity for entropic mirror descent. |
| `Formal.Stats.MirrorDescent.curvature_submod_bound` | Conforti–Cornuéjols (1984) finite-$k$ and $(1 - e^{-c})/c$ curvature-sharpened greedy bounds. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.MirrorDescent FormalTests.Axioms
python3 -m scripts.verify mirror-descent-barriers
python3 -m unittest tests/test_mirror_descent.py -v
```
