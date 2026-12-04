# Statement Correspondence — `crn-paired-seed-variance-barriers`

Formalized in [CRNVariance.lean](../../formal/Formal/Stats/CRNVariance.lean) under namespace `Formal.Stats.CRNVariance`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (CRN paired variance) | `Formal.Stats.CRNVariance.crn_paired_variance` | Strict reduction iff $\rho > 0$ and exact $1/(1 - \rho)$ speedup. |
| Theorem 2 (Antithetic variates) | `Formal.Stats.CRNVariance.antithetic_var_drop` | Strict reduction iff $\rho < 0$ and zero variance at $\rho = -1$. |
| Theorem 3 (Seat-swap cancellation) | `Formal.Stats.CRNVariance.seat_swap_unbiased` | Identical cancellation of arbitrary first-player bias $b$. |
| Theorem 4 (Stratified variance) | `Formal.Stats.CRNVariance.stratified_var_drop` | Exact Law-of-Total-Variance within-vs-between decomposition. |
| Theorem 5 (RNG desync penalty) | `Formal.Stats.CRNVariance.rng_desync_penalty` | Exact variance inflation $2(\rho_{\mathrm{sync}} - \rho_{\mathrm{desync}})\sigma_X\sigma_Y$. |
