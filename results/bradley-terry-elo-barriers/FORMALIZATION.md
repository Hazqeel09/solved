# Formalization — `bradley-terry-elo-barriers`

Module: [formal/Formal/Stats/BradleyTerry.lean](../../formal/Formal/Stats/BradleyTerry.lean), namespace `Formal.Stats.BradleyTerry`. Imports `Formal.Stats.MirrorDescent` (Hoeffding's lemma). Toolchain: Lean 4.34.1 with Mathlib (see `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.BradleyTerry.bt_transitivity_odds` | For all real `r₁ r₂ r₃`: `0 < σ(r₁-r₂) < 1`, `σ(r₁-r₂) + σ(r₂-r₁) = 1`, and `log(σ(r₁-r₃)/(1-σ(r₁-r₃)))` equals the sum of the corresponding log-odds for `(r₁,r₂)` and `(r₂,r₃)`. |
| 2 | `Formal.Stats.BradleyTerry.intransitive_cycle_wall` | For all real `r₁ r₂ r₃`: `min (σ(r₁-r₂)) (min (σ(r₂-r₃)) (σ(r₃-r₁))) ≤ 1/2`. |
| 3 | `Formal.Stats.BradleyTerry.bt_nll_strict_convex` | For every `d`: `HasDerivAt (t ↦ log(1+exp(-t))) (-(1-σ d)) d`, `HasDerivAt (t ↦ -(1-σ t)) (σ d (1-σ d)) d`, `0 < σ d (1-σ d) ≤ 1/4`. |
| 3 | `Formal.Stats.BradleyTerry.bt_nll_strictConvexOn` | `StrictConvexOn ℝ univ (t ↦ log(1+exp(-t)))`. |
| 4a | `Formal.Stats.BradleyTerry.bt_margin_le` | For `Δ > 0`: `0 < σ Δ - 1/2 ≤ Δ/4`. |
| 4b | `Formal.Stats.BradleyTerry.bernW_sum` | For every `μ : ℝ`, `N : ℕ`: `∑ ω : Fin N → Bool, bernW μ ω = 1` (an algebraic identity valid for all real `μ`). |
| 4c | `Formal.Stats.BradleyTerry.bern_lower_tail` | For `1/2 ≤ μ ≤ 1`, `N : ℕ`: `∑ ω with 2·wins ω ≤ N, bernW μ ω ≤ exp(-2·N·(μ-1/2)²)`. |
| 4d | `Formal.Stats.BradleyTerry.bt_hoeffding_sample_sufficient` | For `Δ > 0`, `δ > 0`, `δ < 1` (the hypothesis `δ < 1` is unused) and `log(1/δ) ≤ 2N(σ Δ - 1/2)²`: `∑ ω with 2·wins ω ≤ N, bernW (σ Δ) ω ≤ δ`. |
| 4e | `Formal.Stats.BradleyTerry.hoeffding_size_ge` | For `Δ > 0`, `0 < δ < 1`: `8 log(1/δ)/Δ² ≤ log(1/δ)/(2(σ Δ - 1/2)²)`. |
| 5 | `Formal.Stats.BradleyTerry.elo_kfactor_drift` | For `K > 0`, `0 ≤ y ≤ 1`, `0 < p < 1`, any real `p_true`: `|K(y-p)| < K`; the two-point expectation identity; `K² p_true (1-p_true) ≤ K²/4` (needs no bound on `p_true` as stated, since the right side is a square-completion; PROOF.md takes `p_true ∈ [0,1]`); and the variance identity `p_true (K(1-p)-K(p_true-p))² + (1-p_true)(K(0-p)-K(p_true-p))² = K² p_true(1-p_true)`. |

`σ d = btProb d = 1/(1+exp(-d))`; `wins ω = ∑ᵢ (if ωᵢ then 1 else 0 : ℝ)`; `bernW μ ω = ∏ᵢ (if ωᵢ then μ else 1-μ)`.

## Modelling assumptions taken as hypotheses

- None beyond the definitions. The independent-games model is the product space `Fin N → Bool` with weights `bernW`; `bernW_sum` shows they sum to 1 (nonnegativity for `μ ∈ [0,1]` is not a Lean statement).

## Not formalized

- Any lower bound (necessity) on the number of games needed to distinguish players; PROOF.md claims none.
- Maximum-likelihood estimation properties of Bradley–Terry ratings.
- The earlier theorem named `elo_sample_complexity` assumed the Hoeffding bound as a hypothesis (`hN`); it has been removed and replaced by `bt_margin_le`, `bern_lower_tail` and `bt_hoeffding_sample_sufficient`, which prove the Hoeffding step.

## Trust

Kernel-checked Lean with Mathlib; no `sorry`, `axiom`, `native_decide`. The axiom audit in `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator and should list `[propext, Classical.choice, Quot.sound]` for these theorems.
