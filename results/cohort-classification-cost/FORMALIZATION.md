# Formalization: cohort-classification-cost

Module: `formal/Formal/Stats/ThresholdScreening.lean` (imports `Formal.Stats.Divergence`); namespace `Solved.Stats.Screening`; Lean 4.34.1 with Mathlib. Outcome spaces are finite.

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 (decomposition) | `Solved.Stats.Screening.protocolKL_eq_sum_expectedPulls` | `protocolKL π ν ν' = Σ_a expectedPulls π ν a · finKL (ν a) (ν' a)` for every valid protocol (tree). |
| 1 (transportation) | `Solved.Stats.Screening.adaptive_transportation_lemma` | Valid `π`, `ν` probability vectors, `ν'` strictly positive probability vectors, `0 < E_{ν'}[dec] < 1`: `binKL (E_ν dec) (E_{ν'} dec) ≤ Σ_a E_ν[N_a] KL(ν_a‖ν'_a)`. |
| 2 | `Solved.Stats.Screening.symKL_le_binKL_of_errors` | `0 ≤ a ≤ δ < 1/2`, `1−δ ≤ b < 1` ⇒ `symKL δ ≤ binKL a b`. |
| 3 | `Solved.Stats.Screening.adaptive_arm_pulls_lower` | Valid `π`, `ν'` positive, `ν'_a = ν_a` for `a ≠ i`, `0<δ<1/2`, `E_ν dec ≤ δ`, `1−δ ≤ E_{ν'} dec < 1` ⇒ `symKL δ ≤ E_ν[N_i] · finKL (ν i) (ν' i)`. |
| 4 | `Solved.Stats.Screening.symKL_antitone_and_convex` | `symKL` antitone and convex on `(0, 1/2]`. |
| 5 | `Solved.Stats.Screening.symKL_sum_lower_of_prod_error` | `N>0`, `0<δ<1/2`, `d>0`, `ε_i ∈ (0,1/2]`, `1−δ ≤ ∏(1−ε_i)`, `symKL(ε_i)/d ≤ m_i` ⇒ `(N/d) symKL(1−(1−δ)^{1/N}) ≤ Σ m_i`. (Formerly `product_separable_fwer_lower`.) |
| 5' | `Solved.Stats.Screening.product_separable_cost_lower` | `N` valid single-arm protocols `π i` (`K = 1`), laws `ν i`, strictly positive `ν' i`, `finKL (ν i) (ν' i) ≤ d`, `E_{ν' i}[dec] < 1`, and for every `c : Fin N → Bool`: `1−δ ≤ ∏_i (if c i then E_{ν' i}[dec] else 1 − E_{ν i}[dec])` ⇒ `(N/d) symKL(1−(1−δ)^{1/N}) ≤ Σ_i expectedPulls (π i) (fun _ => ν i) 0`. |
| 6 | `Solved.Stats.Screening.union_bound_equal_allocation` | `σ,Δ,δ>0`, `n ≥ (8σ²/Δ²) ln(N/δ)` and per-arm `err_i ≤ exp(−nΔ²/(8σ²))` ⇒ `Σ err_i ≤ δ`. (Formerly `sufficient_equal_allocation`.) |
| 7 | `Solved.Stats.Screening.symKL_star_lt_log_ratio` | `δ/N ≤ ε* ≤ −ln(1−δ)/N` and `symKL ε* < ln(N/δ)`. |

Helper lemmas added: `symKL_pos` and `prod_le_factor` (used in 5').

## Modelling assumptions taken as hypotheses

- Independence across arms in 5' is encoded by the form of the hypothesis: the joint correct-decision probability in configuration `c` is the product of per-arm probabilities. It is not derived from a joint measure.
- Result 6: the per-arm tail bound `err_i ≤ exp(...)` is a hypothesis (sub-Gaussianity is not formalized).
- Result 5: per-arm cost `m_i ≥ symKL(ε_i)/d` and the product FWER inequality are hypotheses (they are derived from protocols in 5').
- 5': `E_{ν' i}[dec] < 1` and `KL ≤ d` are hypotheses.

## Not formalized

- Gaussian observation model, the Gaussian KL `Δ²/(2σ²)`, Gaussian or Hoeffding tails.
- Any matching-constant statement between the lower bound and equal allocation (the previous "constant 1" claim was withdrawn; the true ratio against `d = Δ²/(2σ²)` tends to 4 and is only tested numerically with interval arithmetic).
- Correlated adaptive protocols across arms.

## Trust

Kernel-checked Lean; the axiom audit in `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator. The checker rejects `sorry`, `admit`, `native_decide`, `axiom`.
