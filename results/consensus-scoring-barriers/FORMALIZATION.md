# Formalization Notes: Probabilistic Consensus Scoring and Log-Odds Pooling

All five theorems in [`PROOF.md`](PROOF.md) are formalized completely in Lean 4.34.1 / Mathlib with zero `sorry`, `admit`, or custom axioms in [`formal/Formal/Stats/Consensus.lean`](../../formal/Formal/Stats/Consensus.lean):

| Theorem | Lean declaration | Key content |
| --- | --- | --- |
| 21.1 | `Formal.Stats.Consensus.brier_ambiguity_and_propriety` | Brier score strict propriety and exact Krogh–Vedelsby ambiguity decomposition for linear pooling |
| 21.2 | `Formal.Stats.Consensus.logpool_chernoff_ambiguity` | Generalized Chernoff affinity `Z_w ≤ 1`, exact log-pool KL ambiguity decomposition `KL(Q ‖ P_log) = ∑ w_m KL(Q ‖ P_m) - C_w(P)`, and forward-KL centroid optimality |
| 21.3 | `Formal.Stats.Consensus.linpool_vs_logpool_exact_gap` | Exact pool comparison `KL(Q ‖ P_lin) - KL(Q ‖ P_log) = C_w(P) - E_Q[δ]`, universal bounds `KL(P_log ‖ P_lin) ≤ C_w(P) ≤ E_{P_lin}[δ]`, and exact Jeffreys disagreement symmetry |
| 21.4 | `Formal.Stats.Consensus.linpool_jsd_centroid_ceiling` | Reverse-KL centroid optimality of `P_lin`, exact entropy-excess identity `JSD_w = H(P_lin) - ∑ w_m H(P_m)`, and weight-entropy ceiling `JSD_w ≤ H(w)` |
| 21.5 | `Formal.Stats.Consensus.bayes_prior_shift_logit_law` | Exact additive log-odds prior-shift recalibration and strict ranking invariance |

All declarations are registered in [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) and audited to depend only on `[propext, Classical.choice, Quot.sound]`.
