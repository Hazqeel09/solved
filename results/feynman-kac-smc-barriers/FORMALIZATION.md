# Formalization: `feynman-kac-smc-barriers`

- **Modules:** [`formal/Formal/Physics/FeynmanKacSMC.lean`](../../formal/Formal/Physics/FeynmanKacSMC.lean)
  (imports `Formal.Stats.Divergence` and `Formal.Stats.GoodhartBounds`, which are owned by another batch and
  are used here only through `finKL`, `finChi2`, `finRenyi2`, `finRelESS`, `finMean`, `finVar`, `iidLaw`,
  `gibbsTilt`, `finMGF`, `finCGF`)
- **Namespace:** `Solved.Physics.SMC`
- **Toolchain:** Lean 4.34.1 + Mathlib (commit pinned in `formal/lake-manifest.json`)

| PROOF.md result | Lean theorem (`Solved.Physics.SMC.*`) | Exact content of the Lean statement |
|---|---|---|
| 1 | `fk_telescoping_normalizer` | `[Fintype α]`, `μ₀ ≥ 0`, `∑ μ₀ = 1`, `G t x > 0`, `M t x y ≥ 0`, `∑_y M t x y = 1`: for all `t`, `0 < ∑ x, fkUnnorm … t x` and `∑ x, fkUnnorm … t x = ∏ k ∈ range t, fkStepZ … k`; `∑ x, fkNorm … t x = 1`; `fkNorm … (t+1) y = ∑ x, (fkNorm … t x * G t x / fkStepZ … t) * M t x y`. |
| 2 | `empirical_ess_bounds` | `0 < N`, `w ≥ 0`, `0 < ∑ w`: `1 ≤ empiricalESS w ≤ N`; `empiricalESS w = N/(1 + cv2)`; `empiricalESS w = N ↔ ∀ i, w i = S/N`; `empiricalESS w = 1 ↔ ∃ i₀, ∀ j ≠ i₀, w j = 0`. |
| 3 | `product_law_chi2_tensorization` | `P t x > 0`, `∑ P t = 1`, `∑ Q t = 1` (no sign condition on `Q` in the statement): `1 + finChi2 (prodLaw T Q) (prodLaw T P) = ∏ t, (1 + finChi2 (Q t) (P t))`; `finRenyi2 … = ∑ t, finRenyi2 (Q t) (P t)`; `finRelESS … = exp (-∑ t, finRenyi2 (Q t) (P t))`; and `∀ δ, (∀ t, δ ≤ finRenyi2 (Q t) (P t)) → finRelESS … ≤ exp (-δ * T)`. |
| 4 | `finite_sample_is_l1_lower_bound` | `p > 0`, `∑ p = 1`, `q ≥ 0`, `∑ q = 1`, `N : ℕ`, `0 < t`; with `L = exp (finKL q p - t)`, `inA x := L ≤ q x / p x`, `Q_A`, `V_q = finVar q (log (q/p))`, `Zhat`: (a) `1 - V_q/t² ≤ Q_A`; (b) `1 - N * exp (t - finKL q p) ≤ ∑_{xs : Fin N → α} [∀ i, ¬ inA (xs i)] iidLaw N p xs`; (c) `max 0 (1 - V_q/t²) * max 0 (1 - N exp(t - KL)) ≤ finMean (iidLaw N p) (fun xs => |Zhat xs - Q_A|)`. |
| 5(a), 5(b), 6 (bound) | `tempering_renyi2_variance_bound` | `p₀ > 0`, `∑ p₀ = 1`, `U`, `V` with `∀ γ, finVar (gibbsTilt p₀ (-U) γ) U ≤ V`: (a) `∀ γ Δ, 0 ≤ Δ → finRenyi2 (P_{γ+Δ}) (P_γ) ≤ V * Δ²`; (b) for `0 < T`, `0 ≤ β`, the sum over `k : Fin T` of `finRenyi2 (P_{(k+1)β/T}) (P_{kβ/T}) ≤ V β²/T`; (c) for `v > 0`, `∑ Δ = β`: `β²/∑ v⁻¹ ≤ ∑ v Δ²`. |
| 6 (attainment, uniqueness) | `inverse_variance_schedule_unique_optimum` | `0 < T`, `v > 0`: `∑ t, β v_t⁻¹/∑ v⁻¹ = β`; `∑ v_t (β v_t⁻¹/∑ v⁻¹)² = β²/∑ v⁻¹`; and for every `Δ` with `∑ Δ = β`: `∑ v Δ² = β²/∑ v⁻¹ ↔ ∀ t, Δ t = β v_t⁻¹/∑ v⁻¹`. |
| 7 | `multinomial_resampling_variance` | `w ≥ 0`, `∑ w = 1`, `0 < M`: `finMean (iidLaw M w) (sampleAvg M f) = finMean w f`, `finVar (iidLaw M w) (sampleAvg M f) = finVar w f / M`, and it is `≥ 0`. |
| 8 | `rao_blackwell_variance_drop` | `p ≥ 0` (finite `α`, `γ` with `DecidableEq`), `fhat = condExp p f T`: `finMean p fhat = finMean p f`; `finVar p f = finVar p fhat + finMean p (f - fhat)²`; `finVar p fhat ≤ finVar p f`. |
| 9 | `is_normalizer_variance_identity` | `p > 0`, `∑ p = 1`, `0 < finMean p g`, `0 < N`: `finMean (iidLaw N p) (sampleAvg N g) = Z`; `finVar (iidLaw N p) (sampleAvg N g)/Z² = finChi2 q p / N` with `q = p g / Z`; and the equivalence for `ε > 0`. |

## Modelling assumptions taken as hypotheses

- Result 5: the uniform variance bound `∀ γ, Var_{P_γ}(U) ≤ V` is a hypothesis of the Lean theorem. It is not
  derived (Popoviciu's inequality supplies a valid `V` but is not used in Lean).
- Results 3, 4, 7, 9 concern independent (i.i.d. or product) sampling; this is part of the statement, not an
  assumption about any SMC algorithm.

## Not formalized

- Any sequential Monte Carlo algorithm, general SIS with Markov proposals, unbiasedness or convergence of SMC
  normalizer estimators, adaptive resampling.
- The Chatterjee–Diaconis theorem itself (their Theorem 1.1); Lean proves a different Chebyshev/union-bound
  statement (Result 4).
- The Gaussian remark (`D_2 = σ²Δ²` for tilted Gaussians): informal; checked symbolically in the Python tests
  only.
- Feynman–Kac formulae beyond the finite telescoping identity (Result 1).

## Trust

All theorems are kernel-checked. The generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) records that every theorem listed in the
catalogue depends only on `propext`, `Classical.choice`, `Quot.sound`. The repository checker rejects `sorry`,
`admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe` and `debug.skipKernelTC`.

Renamed in this revision: `sis_exponential_ess_collapse` is now `product_law_chi2_tensorization`,
`chatterjee_diaconis_kl_barrier` is now `finite_sample_is_l1_lower_bound`, and
`smc_annealing_bridge_collapse` is now `tempering_renyi2_variance_bound`.
