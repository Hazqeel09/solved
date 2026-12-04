# Statement Correspondence — `chernoff-stein-attribution-barriers`

Formalized in [ChernoffStein.lean](../../formal/Formal/Stats/ChernoffStein.lean) under namespace `Formal.Stats.ChernoffStein`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Neyman-Pearson) | `Formal.Stats.ChernoffStein.neyman_pearson_opt` | Exact finite-space likelihood-ratio test optimality. |
| Theorem 2 (Chernoff ceiling) | `Formal.Stats.ChernoffStein.chernoff_t_ceiling` | Exact Bayes overlap bound $\sum \min(p, q) \le \sum p^t q^{1-t}$. |
| Theorem 3 (Product exp decay) | `Formal.Stats.ChernoffStein.product_exp_decay` | Exact $B^L = e^{-LC}$ identity and strict length decay. |
| Theorem 4 (Min document length) | `Formal.Stats.ChernoffStein.min_doc_len_floor` | Exact iff length floor $\ln(1/\varepsilon)/C \le L$. |
| Theorem 5 (Multi-class union) | `Formal.Stats.ChernoffStein.multiclass_union_exp` | Union-bound ceiling $M e^{-L C_{\min}}$ across $M$ rivals. |
