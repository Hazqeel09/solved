# Statement Correspondence — `james-stein-shrinkage-dominance`

Formalized in [JamesStein.lean](../../formal/Formal/Stats/JamesStein.lean) under namespace `Formal.Stats.JamesStein`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Emp-Bayes shrinkage) | `Formal.Stats.JamesStein.emp_bayes_opt_shrink` | Unique MSE-minimizing shrinkage strictly dominating MLE. |
| Theorem 2 (Positive-part dominance) | `Formal.Stats.JamesStein.pos_part_dominates` | Strict Hilbert-space MSE improvement upon truncating $s < 0$. |
| Theorem 3 (Stein $d \ge 3$ wall) | `Formal.Stats.JamesStein.stein_dim3_dominance` | Strict risk reduction for $d \ge 3$ vs. vanishing at $d = 2$. |
| Theorem 4 (Target-encoding opt) | `Formal.Stats.JamesStein.target_encode_mse` | Global optimality of smoothing $m^* = \sigma^2/\tau^2$. |
| Theorem 5 (Precision pooling) | `Formal.Stats.JamesStein.hier_prior_pooling` | Posterior variance strictly dominates both prior and sample variances. |
