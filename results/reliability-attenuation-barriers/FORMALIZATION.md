# Formalization Notes: Assay Reliability Attenuation and Anytime-Valid $e$-Values

All five theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Stats/Reliability.lean`](../../formal/Formal/Stats/Reliability.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 22.1 | `Formal.Stats.Reliability.spearman_brown_icc_inversion` | Exact Shrout–Fleiss `ICC(1, k)` Spearman–Brown formula, minimum-replicate inversion, and strictly decreasing marginal gains |
| 22.2 | `Formal.Stats.Reliability.assay_noise_r2_ceiling` | Exact assay-noise attenuation `R^2(Ŷ, Y_obs) = ρ_Y * R^2(Ŷ, Y_true) ≤ ρ_Y` with oracle attainment and irreducible MSE noise floor |
| 22.3 | `Formal.Stats.Reliability.ville_maximal_inequality` | First-principles Doob optional stopping theorem and Ville's maximal inequality `P(∃ t ≤ T, M_t ≥ c) ≤ E[M_0] / c` on finite filtrations |
| 22.4 | `Formal.Stats.Reliability.evalue_gro_and_mixture_regret` | Convex-mixture `e`-value merging, exact GRO likelihood-ratio optimality `E_Q[ln E] ≤ KL(Q ‖ P)`, and logarithmic mixture regret bound |
| 22.5 | `Formal.Stats.Reliability.peeking_pvalue_inflation` | Exact 2-step optional-stopping Type-I error inflation from `α` to `2α - α^2 > α` |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
