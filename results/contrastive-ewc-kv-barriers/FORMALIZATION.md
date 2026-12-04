# Statement Correspondence — `contrastive-ewc-kv-barriers`

Formalized in [ContrastiveInfo.lean](../../formal/Formal/Stats/ContrastiveInfo.lean) under namespace `Formal.Stats.ContrastiveInfo`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (InfoNCE $\ln K$ cap) | `Formal.Stats.ContrastiveInfo.infonce_logk_cap` | Nonnegativity, tied-logit $\ln K$ value, and mutual-information cap. |
| Theorem 2 (Alignment-uniformity) | `Formal.Stats.ContrastiveInfo.align_unif_decomp` | Exact cosine-vs-squared-Euclidean identity on unit sphere. |
| Theorem 3 (EWC Pareto opt) | `Formal.Stats.ContrastiveInfo.ewc_pareto_opt` | Exact Fisher-quadratic minimizer and irreducible trade-off floor. |
| Theorem 4 (KV-cache drift) | `Formal.Stats.ContrastiveInfo.kv_cache_logit_err` | Cauchy-Schwarz attention-logit perturbation ceiling $\|q\|\varepsilon/\sqrt{d}$. |
| Theorem 5 (Attention sink floor) | `Formal.Stats.ContrastiveInfo.attn_sink_floor` | Simplex mass conservation forcing $m \le a_s$ onto sink token. |
