# Statement Correspondence — `speculative-decoding-barriers`

Formalized in [SpecDecode.lean](../../formal/Formal/Stats/SpecDecode.lean) under namespace `Formal.Stats.SpecDecode`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Lossless rejection) | `Formal.Stats.SpecDecode.spec_rejection_lossless` | Pointwise exact target marginal preservation and normalized residual distribution. |
| Theorem 2 (Acceptance-TV duality) | `Formal.Stats.SpecDecode.spec_accept_tv_identity` | Exact identity $\sum \min(p_x, q_x) = 1 - \frac{1}{2}\sum |p_x - q_x|$. |
| Theorem 3 (Expected tokens) | `Formal.Stats.SpecDecode.spec_expected_tokens` | Exact geometric sum $(1 - \alpha^{\gamma+1})/(1 - \alpha)$ and ceiling $1/(1 - \alpha)$. |
| Theorem 4 (Speedup crossover) | `Formal.Stats.SpecDecode.spec_speedup_crossover` | Exact $S(1) > 1 \iff c < \alpha$ wall and universal ceiling for all $\gamma$. |
| Theorem 5 (Draft stopping rule) | `Formal.Stats.SpecDecode.spec_draft_gain_rule` | Exact necessary-and-sufficient condition for $S(\gamma) < S(\gamma + 1)$. |
