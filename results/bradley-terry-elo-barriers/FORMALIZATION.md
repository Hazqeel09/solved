# Statement Correspondence — `bradley-terry-elo-barriers`

Formalized in [BradleyTerry.lean](../../formal/Formal/Stats/BradleyTerry.lean) under namespace `Formal.Stats.BradleyTerry`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Log-odds transitivity) | `Formal.Stats.BradleyTerry.bt_transitivity_odds` | Probability bounds $(0, 1)$, complementarity, and additive log-odds transitivity. |
| Theorem 2 (Cycle impossibility) | `Formal.Stats.BradleyTerry.intransitive_cycle_wall` | Universal ceiling $\min(p_{12}, p_{23}, p_{31}) \le 1/2$ for all 1D scalar ratings. |
| Theorem 3 (NLL strict convexity) | `Formal.Stats.BradleyTerry.bt_nll_strict_convex` | Exact first and second `HasDerivAt` identities and global $0 < \ell''(d) \le 1/4$. |
| Theorem 4 ($1/\Delta^2$ sample wall) | `Formal.Stats.BradleyTerry.elo_sample_complexity` | Advantage bound $\sigma(\Delta) - 1/2 \le \Delta/4$ and quadratic floor $8\ln(1/(2\delta))/\Delta^2 \le N$. |
| Theorem 5 (Elo step & variance) | `Formal.Stats.BradleyTerry.elo_kfactor_drift` | Step cap $|K(y - p)| < K$, unbiased drift $K(p_{\mathrm{true}} - p)$, and variance ceiling $K^2/4$. |
