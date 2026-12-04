# Statement Correspondence — `federated-drift-compression-barriers`

Formalized in [FedCompress.lean](../../formal/Formal/Stats/FedCompress.lean) under namespace `Formal.Stats.FedCompress`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Top-$k$ contraction) | `Formal.Stats.FedCompress.topk_contraction` | Exact $(1 - k/d)$ discarded tail energy bound on arbitrary finite sets. |
| Theorem 2 (Parallel averaging) | `Formal.Stats.FedCompress.unbiased_parallel_var` | Exact $\omega/M$ variance reduction across $M$ unbiased compressors. |
| Theorem 3 (Client-drift decomp) | `Formal.Stats.FedCompress.client_drift_decomp` | Exact Hilbert-space squared-norm heterogeneity decomposition. |
| Theorem 4 (Error-feedback ball) | `Formal.Stats.FedCompress.error_feedback_decay` | Invariant absorbing residual ceiling $((1 - \delta)/\delta) G$. |
| Theorem 5 (Comm-comp Pareto) | `Formal.Stats.FedCompress.comm_comp_pareto` | Exact local-step optimum $H^* = \sqrt{t_{\mathrm{comm}}/c}$. |
