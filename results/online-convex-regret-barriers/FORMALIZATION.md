# Statement Correspondence — `online-convex-regret-barriers`

Formalized in [OnlineConvex.lean](../../formal/Formal/Stats/OnlineConvex.lean) under namespace `Formal.Stats.OnlineConvex`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (OGD telescoping) | `Formal.Stats.OnlineConvex.ogd_regret_telescope` | Exact Hilbert-space $T$-round OGD regret ceiling. |
| Theorem 2 (Optimal step size) | `Formal.Stats.OnlineConvex.ogd_opt_stepsize` | Exact $D G \sqrt{T}$ optimum at $\eta^* = D/(G\sqrt{T})$. |
| Theorem 3 (Projected OGD) | `Formal.Stats.OnlineConvex.proj_ogd_preserve` | Preservation of single-step OGD bound under projection. |
| Theorem 4 (AdaGrad telescope) | `Formal.Stats.OnlineConvex.adagrad_telescope` | Exact $\sum a_k/\sqrt{S_{k+1}} \le 2(\sqrt{S_T} - \sqrt{S_0})$ bound. |
| Theorem 5 (Strongly convex step) | `Formal.Stats.OnlineConvex.strong_conv_step` | Exact $1/\eta_t - 1/\eta_{t-1} - \mu = 0$ cancellation. |
