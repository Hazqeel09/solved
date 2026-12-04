# Statement Correspondence — `ledoit-wolf-shrinkage-barriers`

Formalized in [LedoitWolf.lean](../../formal/Formal/Stats/LedoitWolf.lean) under namespace `Formal.Stats.LedoitWolf`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Ledoit-Wolf shrinkage) | `Formal.Stats.LedoitWolf.lw_opt_shrinkage` | Unique optimal $\alpha^* = b^2/(b^2+d^2)$ strictly beating both endpoints. |
| Theorem 2 (Condition contraction) | `Formal.Stats.LedoitWolf.shrink_cond_contract` | Strict eigenvalue condition-number contraction under linear shrinkage. |
| Theorem 3 ($n < p$ rank wall) | `Formal.Stats.LedoitWolf.sample_cov_rank_wall` | Rank deficit $p - n \ge 1$ and ratio $n/p < 1$. |
| Theorem 4 (Marchenko-Pastur $\kappa$) | `Formal.Stats.LedoitWolf.marchenko_pastur_cond` | Monotonicity and $1/(1 - \sqrt{\gamma})^2$ condition blow-up floor. |
| Theorem 5 (Regularized LDA SNR) | `Formal.Stats.LedoitWolf.reg_lda_snr_floor` | Positive finite SNR ceiling $\Delta^2/\alpha$ at singular eigenvalues. |
