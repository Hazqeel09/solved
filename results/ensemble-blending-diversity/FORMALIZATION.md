# Statement Correspondence — `ensemble-blending-diversity`

Formalized in [EnsembleBlend.lean](../../formal/Formal/Stats/EnsembleBlend.lean) under namespace `Formal.Stats.EnsembleBlend`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Krogh–Vedelsby) | `Formal.Stats.EnsembleBlend.krogh_vedelsby_id` | Exact convex-blend ambiguity identity and error reduction inequality. |
| Theorem 2 (Equicorrelated floor) | `Formal.Stats.EnsembleBlend.equicorr_var_floor` | Irreducible correlation floor $\rho\sigma^2$ and monotonicity in ensemble size $M$. |
| Theorem 3 (Weak uncorrelated gain) | `Formal.Stats.EnsembleBlend.weak_uncorr_improves` | Exact optimal blend $v_1 v_2/(v_1 + v_2) < \min(v_1, v_2)$ and quadratic excess. |
| Theorem 4 (Probability blend gain) | `Formal.Stats.EnsembleBlend.prob_blend_beats_avg` | Strict log-loss improvement of arithmetic probability averaging over individual mean. |
| Theorem 5 (Extrapolation blow-up) | `Formal.Stats.EnsembleBlend.neg_weight_var_blowup` | Exact $1 + 2\alpha + 2\alpha^2$ variance inflation for negative-weight extrapolation. |
