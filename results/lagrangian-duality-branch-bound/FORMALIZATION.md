# Statement Correspondence — `lagrangian-duality-branch-bound`

Formalized in [LagrangeDual.lean](../../formal/Formal/Stats/LagrangeDual.lean) under namespace `Formal.Stats.LagrangeDual`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Weak duality) | `Formal.Stats.LagrangeDual.weak_duality_exact` | Exact $d \le f(x^*)$ for feasible $x^*$ and $\lambda \ge 0$. |
| Theorem 2 (Complementary slackness) | `Formal.Stats.LagrangeDual.comp_slack_cert` | Zero-duality-gap global primal optimality certificate. |
| Theorem 3 (B&B pruning) | `Formal.Stats.LagrangeDual.bnb_prune_sound` | Exact soundness of fathoming branches with $\mathrm{lb} \ge f(x_{\mathrm{inc}})$. |
| Theorem 4 (Polyak contraction) | `Formal.Stats.LagrangeDual.polyak_step_contract` | Strict Hilbert-space squared-distance contraction. |
| Theorem 5 (Dual concavity) | `Formal.Stats.LagrangeDual.dual_concavity_bound` | Pointwise affine concavity envelope for dual lower bounds. |
