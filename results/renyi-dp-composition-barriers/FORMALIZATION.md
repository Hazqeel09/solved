# Statement Correspondence — `renyi-dp-composition-barriers`

Formalized in [RenyiDP.lean](../../formal/Formal/Stats/RenyiDP.lean) under namespace `Formal.Stats.RenyiDP`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Gaussian RDP) | `Formal.Stats.RenyiDP.gaussian_rdp_exact` | Positivity and strict noise-scale decay of $\alpha\Delta^2/(2\sigma^2)$. |
| Theorem 2 (Additive composition) | `Formal.Stats.RenyiDP.rdp_additive_comp` | Exact $T$-fold sequential RDP summation ceiling. |
| Theorem 3 (Optimal conversion) | `Formal.Stats.RenyiDP.rdp_to_dp_opt_alpha` | Exact global minimum $B + 2\sqrt{BL}$ at $\alpha^* = 1 + \sqrt{L/B}$. |
| Theorem 4 (Utility variance floor) | `Formal.Stats.RenyiDP.privacy_utility_var` | Exact iff noise variance floor $T\alpha\Delta^2/(2\varepsilon) \le \sigma^2$. |
| Theorem 5 (Post-processing) | `Formal.Stats.RenyiDP.rdp_postproc_mono` | Preservation under post-processing and order monotonicity. |
