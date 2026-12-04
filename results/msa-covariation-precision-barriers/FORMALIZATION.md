# Statement Correspondence — `msa-covariation-precision-barriers`

Formalized in [MSACovariation.lean](../../formal/Formal/Stats/MSACovariation.lean) under namespace `Formal.Stats.MSACovariation`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Cluster $N_{\mathrm{eff}}$ bounds) | `Formal.Stats.MSACovariation.neff_cluster_bounds` | Two-sided cluster-size bounds $|\iota|/M \le \sum m_i^{-1} \le |\iota|$. |
| Theorem 2 (Markov partial zero) | `Formal.Stats.MSACovariation.markov_partial_zero` | Exact vanishing of $\rho_{13\mid 2}$ vs. nonzero transitive $|\rho_{13}|$. |
| Theorem 3 (2x2 precision identity) | `Formal.Stats.MSACovariation.schur_precision_id` | Exact inverse of 2x2 correlation matrix and diagonal inflation $\Theta_{11} \ge 1$. |
| Theorem 4 (Correlation variance floor) | `Formal.Stats.MSACovariation.corr_variance_floor` | Strict depth decay and sample requirement $(1 - \rho^2)^2 / \varepsilon \le N$. |
| Theorem 5 (Transitive PPV drop) | `Formal.Stats.MSACovariation.transitive_ppv_drop` | Exact PPV attenuation ratio $1 + F_{\mathrm{tr}} / (T + F_0)$. |
