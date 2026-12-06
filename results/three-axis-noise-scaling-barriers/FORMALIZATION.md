# Formalization — `three-axis-noise-scaling-barriers`

Module: [NoiseScaling.lean](../../formal/Formal/Stats/NoiseScaling.lean); namespace `Formal.Stats.NoiseScaling`; Lean 4.34.1 with Mathlib. It imports `Formal.Stats.CRNVariance` (for `expect`, `expect_lin`, `expect_const`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.NoiseScaling.smoother_risk` | finite `Ω`, `ι`; `∑ p = 1`; `E ε_i = 0`, `E ε_i² = σ2` for all `i`: `smootherRisk p h μ ε = ∑ (σ2 h_i² + (1−h_i)² μ_i²)` |
| 2 | `Formal.Stats.NoiseScaling.smoother_rss` | same hypotheses: `smootherRSS p h μ ε = ∑ (1−h_i)² (σ2 + μ_i²)` |
| 3 | `Formal.Stats.NoiseScaling.mallows_cp_unbiased` | same hypotheses: `smootherRSS + 2σ2 ∑h − card ι · σ2 = smootherRisk` |
| 4 | `Formal.Stats.NoiseScaling.mallows_cp_projection` | additionally `σ2 > 0`, `h_i ∈ {0,1}`: RSS formula `(card ι − q)σ2 + B2`, `RSS/σ2 − n + 2q = q + B2/σ2`, `≥ q`, and equality iff `B2 = 0` |
| 5 | `Formal.Stats.NoiseScaling.ridge_coord_risk_closed` | `λ > 0`: `ridgeCoordRisk σ2 s θ λ = (σ2 (s²)² + λ² (sθ)²)/(s²+λ)²` |
| 5 | `Formal.Stats.NoiseScaling.ridge_insample_risk` | noise hypotheses as in 1: `smootherRisk p (ridgeH s λ) (s θ) ε = ∑ ridgeCoordRisk σ2 (s_i) (θ_i) λ` (any real `λ`) |
| 6 | `Formal.Stats.NoiseScaling.ridge_coord_lt_ols_iff` | `s ≠ 0`, `λ > 0`: `risk(λ) < risk(0) ↔ λ(s²θ² − σ2) < 2σ2 s²` |
| 6 | `Formal.Stats.NoiseScaling.ridge_coord_not_lt_ols` | `s ≠ 0`, `λ > 0`, `λ(s²θ² − σ2) ≥ 2σ2 s²`: not `risk(λ) < risk(0)` |
| 7 | `Formal.Stats.NoiseScaling.ridge_beats_ols` | `σ2 > 0`, `λ > 0`, some `s_i ≠ 0`, `λθ_i² < 2σ2` for every `i` with `s_i ≠ 0`: `∑ risk(λ) < ∑ risk(0)` |
| 8 | `Formal.Stats.NoiseScaling.ridge_variance_bias_monotone` | `σ2 > 0`, `0 < λ₁ < λ₂`: variance term non-increasing (strict if some `s_i ≠ 0`), squared bias non-decreasing (strict if some `s_iθ_i ≠ 0`) |
| 8 | `Formal.Stats.NoiseScaling.ridge_df_monotone` | `0 < λ₁ < λ₂`: `0 ≤ df(λ₁) ≤ card ι`, `df(λ₂) ≤ df(λ₁)`, strict if some `s_i ≠ 0` |
| 9 | `Formal.Stats.NoiseScaling.chinchilla_amgm_opt` | `A,B,C,N,P > 0`, `6NP = C`: `2√(AB)(C/6)^{−α/2} ≤ A N^{−α} + B P^{−α}` (any real `α`) |
| 9 | `Formal.Stats.NoiseScaling.chinchilla_amgm_attained` | `A,B,C,α > 0`: `∃ N P > 0, 6NP = C ∧ A N^{−α} + B P^{−α} = 2√(AB)(C/6)^{−α/2}` |
| 10 | `Formal.Stats.NoiseScaling.three_axis_err_floor` | `A,B,N,P₁,β,σ,df > 0`, `P₁ < P₂`, any real `α`, `E0`: `E0 + σ²df/N < L(P₁)` and `L(P₂) < L(P₁)` for `L(P) = E0 + A N^{−α} + B P^{−β} + σ²df/N` |
| 10 | `Formal.Stats.NoiseScaling.noise_overfit_regime` | assumed form `E0 + B2 + σ² df/N`: strict increase and exact difference |

## Modelling assumptions taken as hypotheses

* The diagonal (singular-coordinate) form of ridge regression and the noise moment conditions `E ε_i = 0`, `E ε_i² = σ²` on a finite probability space.
* The parametric scaling forms in Results 9–10 are assumptions, not derived.

## Not formalized

* The SVD reduction of ridge regression `ŷ = X(XᵀX + λI)⁻¹Xᵀy` to `h_i = s_i²/(s_i² + λ)`, including the passage from `Cov(ε) = σ²I` in the original coordinates to the rotated moment conditions.
* Out-of-sample risk, Gaussian-noise SURE/Stein's lemma (the covariance-penalty form of C_p beyond linear smoothers).
* Removed in this revision: the former `mallows_cp_identity`, which assumed `E RSS = (n−p)σ² + B²` as the definition of `erss`; it is replaced by `mallows_cp_projection`, which derives this value from the noise model.

## Trust

Kernel-checked Lean with no `sorry`, `axiom`, `native_decide`; the axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator (expected axioms `propext`, `Classical.choice`, `Quot.sound`).
