# Formalization — `crn-paired-seed-variance-barriers`

Module: [CRNVariance.lean](../../formal/Formal/Stats/CRNVariance.lean); namespace `Formal.Stats.CRNVariance`; Lean 4.34.1 with Mathlib (no other repository module is imported).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.CRNVariance.variance_lin` | any finite `Ω`, any `p f g : Ω → ℝ`, `c d`: `variance p (c f + d g) = c² variance p f + d² variance p g + 2cd covariance p f g` |
| 1 | `Formal.Stats.CRNVariance.variance_sub` | same hypotheses: `variance p (f − g) = variance p f + variance p g − 2 covariance p f g` |
| 2 | `Formal.Stats.CRNVariance.crn_variance_lt_iff` | `variance p (f − g) < variance p f + variance p g ↔ 0 < covariance p f g` (no hypotheses on `p`) |
| 2 | `Formal.Stats.CRNVariance.cov_sq_le` | `p ≥ 0`: `covariance p f g ^ 2 ≤ variance p f * variance p g` |
| 2 | `Formal.Stats.CRNVariance.cov_self_neg` | `covariance p f f = variance p f` and `covariance p f (−f) = −variance p f` |
| 2 | `Formal.Stats.CRNVariance.variance_sub_corr` | if `sx² = Var f`, `sy² = Var g`, `ρ sx sy = Cov f g` then `Var(f − g) = sx² + sy² − 2ρ sx sy` |
| 3 | `Formal.Stats.CRNVariance.crn_paired_variance` | reals `σX, σY > 0`, `ρ ≤ 1`: nonnegativity, `< independent ↔ 0 < ρ`, and ratio `1/(1−ρ)` when `σX = σY`, `ρ < 1` |
| 3 | `Formal.Stats.CRNVariance.rng_desync_penalty` | `σX, σY > 0`, `ρ_desync < ρ_sync`: exact difference `2(ρ_sync − ρ_desync)σXσY` and strict inequality |
| 4 | `Formal.Stats.CRNVariance.cov_nonpos_of_monotone_antitone` | `Ω` finite linear order, `p ≥ 0`, `∑ p = 1`, `f` monotone, `g` antitone: `covariance p f g ≤ 0` |
| 5 | `Formal.Stats.CRNVariance.antithetic_variance_le` | additionally `σ` an involution, `p∘σ = p`, `σ` antitone, `f` monotone: `Var((f+f∘σ)/2) = (Var f + Cov(f,f∘σ))/2`, `Cov ≤ 0`, `Var((f+f∘σ)/2) ≤ Var f / 2` |
| 6(a) | `Formal.Stats.CRNVariance.antithetic_zero_variance` | `∑ p = 1`, `f ω + f (σ ω) = c` for all `ω`: variance of the antithetic mean is `0` |
| 6(b) | `Formal.Stats.CRNVariance.antithetic_strict_example` | `Fin 3`, `p = 1/3`, `f = ![0,1,2]`, `σ = ![2,1,0]`: antithetic variance `= 0` and `Var f / 2 = 1/3` |
| 6(c) | `Formal.Stats.CRNVariance.antithetic_can_hurt` | `Fin 3`, `p = 1/3`, `f = ![0,1,0]`, `σ = ![2,1,0]`: `Var f / 2 < Var((f+f∘σ)/2)` |
| 7 | `Formal.Stats.CRNVariance.antithetic_var_drop` | reals `σ > 0`, `ρ ≥ −1`: `0 ≤ (1+ρ)σ²/2`, `(1+ρ)σ²/2 < σ²/2 ↔ ρ < 0`, value `0` at `ρ = −1` |
| 7 | `Formal.Stats.CRNVariance.seat_swap_unbiased` | reals: `((μ+b)+(μ−b))/2 = μ` and the mirrored-difference average equals `μA − μB` |
| 8 | `Formal.Stats.CRNVariance.seat_swap_cancels_bias` | `h∘σ = h`, `e∘σ = −e`: pointwise pair mean of `h + b e` equals `h` for every `b` |
| 9 | `Formal.Stats.CRNVariance.total_variance_decomposition` | `p ≥ 0`: `variance p f = ∑ w_i V_i + ∑ w_i (m_i − expect p f)²` with `stratWeight`, `stratMean`, `stratVar` defined from `p`, `s`, `f` |
| 10 | `Formal.Stats.CRNVariance.stratified_within_le` | `p ≥ 0`: `∑ w_i V_i ≤ variance p f` |
| 10 | `Formal.Stats.CRNVariance.stratified_within_eq_iff` | `p ≥ 0`: equality iff `∀ i, w_i ≠ 0 → m_i = expect p f` |

Supporting lemmas (not separate results): `expect_lin`, `expect_const`, `covariance_eq`, `variance_const`, `variance_nonneg`, `expect_comp`, `variance_comp`, `fiber_decomp`.

## Modelling assumptions taken as hypotheses

* The antithetic map `σ` is an order-reversing, `p`-preserving involution (Result 5).
* Scalar results 3 and 7 are stated in the `(σ, ρ)` parametrization; `variance_sub_corr` links them to the finite-space definition of `ρ`.

## Not formalized

* The `1/n` scaling of the variance of means of independent draws, and the estimator variance of stratified sampling with `n_i` draws (checked by enumeration in the Python tests only).
* Multivariate monotone functions (association/FKG), Neyman allocation.
* Removed in this revision: the former `stratified_var_drop`, which stated the decomposition with the within/between sum defined by the formula; it is replaced by `total_variance_decomposition` proved from definitions.

## Trust

Kernel-checked Lean with no `sorry`, `axiom`, `native_decide`; the axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator (expected axioms `propext`, `Classical.choice`, `Quot.sound`).
