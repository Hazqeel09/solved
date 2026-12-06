# Formalization notes: opinion pools and prior-shift recalibration

- Module: `formal/Formal/Stats/Consensus.lean` (imports `formal/Formal/Stats/Divergence.lean`). Namespace `Formal.Stats.Consensus`. Toolchain Lean 4.34.1 with Mathlib.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.Consensus.brier_ambiguity_and_propriety` | `w ≥ 0`, `Σw = 1`: `B(Q,R) − B(Q,Q) = Σ(Q−R)²`, it is `≥ 0`, equals `0` iff `R = Q`; and the Krogh–Vedelsby identity for `linPool` |
| 2 | `Formal.Stats.Consensus.logpool_chernoff_ambiguity` | `w ≥ 0`, `Σw = 1`, `P_m > 0` normalized, `Q ≥ 0` normalized: `0<Z_w≤1`, `C_w ≥ 0`, `KL(Q‖P_log) = Σ w KL(Q‖P_m) − C_w`, `KL(Q‖P_log) ≤ Σ w KL`, `C_w ≤ Σ w KL(Q‖P_m)`, `Σ w KL(P_log‖P_m) = C_w` |
| 3 | `Formal.Stats.Consensus.linpool_vs_logpool_exact_gap` | same hypotheses with `Q` normalized: `δ ≥ 0`; the gap identity; `KL(P_log‖P_lin) ≤ C_w ≤ Σ P_lin δ`; Jeffreys identity |
| 4 | `Formal.Stats.Consensus.linpool_jsd_centroid_ceiling` | `w > 0`, `Σw = 1`, `P_m > 0`, `R > 0` (R not required normalized): centroid decomposition, entropy formula for `weightedJSD`, `0 ≤ JSD`, `JSD ≤ shannonEntropy w` |
| 5 | `Formal.Stats.Consensus.pool_centroid_unique` | `w > 0`, `Σw = 1`, `P_m > 0` normalized: for every normalized `Q ≥ 0`, `Σ w KL(Q‖P_m) = C_w ↔ Q = logPool`; for every normalized `R > 0`, `Σ w KL(P_m‖R) = weightedJSD ↔ R = linPool` |
| 6 | `Formal.Stats.Consensus.bayes_prior_shift_logit_law` | `π₀,π₁ ∈ (0,1)`, `L, L' > 0`: additive logit shift and `bayesPost π₀ L < bayesPost π₀ L' ↔ bayesPost π₁ L < bayesPost π₁ L'` |

Helper lemma `Formal.Stats.Consensus.finKL_eq_zero_iff` (equality case of Gibbs for probability vectors with `p_x ≠ 0 → q_x > 0`).

## Modelling assumptions taken as hypotheses

- Label shift: the likelihood ratio `L` is the same under both priors.
- Predictors are strictly positive probability vectors.

## Not formalized

- The equality case of `JSD_w ≤ H(w)` (disjoint supports), outside the positive-support hypotheses.
- Any claim that one pool dominates the other in general.

## Trust

Lean kernel checking; the generated axiom audit in `formal/FormalTests/Axioms.lean`. No `sorry`, `axiom` or `native_decide`.
