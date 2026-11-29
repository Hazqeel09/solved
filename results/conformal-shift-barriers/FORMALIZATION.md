# Formalization Notes: Weighted Conformal Prediction under Covariate Shift

All five theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Stats/ConformalShift.lean`](../../formal/Formal/Stats/ConformalShift.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 20.1 | `Formal.Stats.ConformalShift.wcp_coverage_sandwich` | Exact leave-one-out calibration-quantile equivalence (with ties), exact `1 - α` lower bound, distinct-score `1 - α + max p_i` ceiling, and exchangeable `1/(n+1)` specialization |
| 20.2 | `Formal.Stats.ConformalShift.wcp_triviality_iff` | Exact bi-implication: WCP outputs trivial full set `ℝ` on test index `k` iff `p_k > α` |
| 20.3 | `Formal.Stats.ConformalShift.wcp_ess_triviality_barrier` | Peak-weight sandwich `1/n_eff ≤ max p_i ≤ 1/√n_eff`, sharp triviality-mass lower bound `(1 - α n_eff)/((1 - α) n_eff)` for `n_eff < 1/α`, and quadratic `n_eff ≥ 1/α^2` non-triviality sufficiency |
| 20.4 | `Formal.Stats.ConformalShift.wcp_weight_misspec_tv_kl` | Exact TV coverage floor `1 - α - finTV p p̂` together with Pinsker and Bretagnolle–Huber KL floors via `Formal.Stats.Divergence` |
| 20.5 | `Formal.Stats.ConformalShift.wcp_ess_chi2_identity` | Exact Kish-ESS vs. Pearson `χ^2` identity `n_eff(p) = (n + 1)/(1 + χ^2(p ‖ u))`, `[1, n + 1]` bounds, and uniform-weight rigidity |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
