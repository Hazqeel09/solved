# Statement Correspondence — `leaderboard-overfit-barriers`

Formalized in [LeaderboardFit.lean](../../formal/Formal/Stats/LeaderboardFit.lean) under namespace `Formal.Stats.LeaderboardFit`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (CV–holdout blend) | `Formal.Stats.LeaderboardFit.cv_pub_inv_var_opt` | Exact inverse-variance quadratic identity and strict dominance over CV-only and holdout-only. |
| Theorem 2 (Public–private shake-up) | `Formal.Stats.LeaderboardFit.public_private_shakeup` | Discrepancy variance exceeding single-split variances and harmonic equal-split floor $4\sigma^2/(n_{\mathrm{pub}} + n_{\mathrm{priv}})$. |
| Theorem 3 (Adaptive probing ceiling) | `Formal.Stats.LeaderboardFit.adaptive_probe_ceil` | Exact equivalence $\sigma\sqrt{2\ln M / n} < \varepsilon \iff M < \exp(n\varepsilon^2/(2\sigma^2))$. |
| Theorem 4 (OOF leakage bias) | `Formal.Stats.LeaderboardFit.oof_leakage_bias_lb` | Exact positive optimistic bias $\rho(L_{\mathrm{true}} - L_{\mathrm{leak}})$. |
| Theorem 5 (Ladder update budget) | `Formal.Stats.LeaderboardFit.ladder_step_budget` | Exact update count cap $k \le B/\eta$. |
