# Exact ridge risk, Mallows C_p unbiasedness and a per-coordinate ridge-versus-OLS criterion for diagonal smoothers

Motivation only: choosing the capacity of a regression model (ridge penalty, effective degrees of freedom) against noise, and the usual parametric data/parameter scaling forms. No claim about any particular learning system is made.

## Setting

* **Singular-coordinate (diagonal) model — modelling assumption.** `ι` is a finite index set (`n = |ι|`). The signal coordinates are `μ_i`, the observations `y_i = μ_i + ε_i`. For a design `X = U diag(s) Vᵀ` and the rotation `Uᵀy`, ridge regression with penalty `λ` acts as `ŷ_i = h_i y_i`, `h_i(λ) = s_i²/(s_i² + λ)`, `μ_i = s_i θ_i`; coordinates with `s_i = 0` have `h_i = 0`. The reduction from a general `X` to this form is the standard SVD computation and is **not formalized**; the theorems are stated in the diagonal form.
* **Noise.** A finite probability space `(Ω, p)` (`∑ p = 1`) and random variables `ε_i : Ω → ℝ` with `E ε_i = 0`, `E ε_i² = σ²`. In the rotated coordinates no independence, Gaussianity or cross-covariance assumption is used (the loss is a sum over coordinates); obtaining these rotated moment conditions from a general design needs `Cov(ε) = σ²I` in the original coordinates (not formalized).
* In-sample risk `R = E‖ŷ − μ‖²`; `RSS = ‖y − ŷ‖²`; `tr H = ∑ h_i` (effective degrees of freedom `df`).
* The three-axis form `E0 + A N^{-α} + B P^{-β} + σ² df/N` and the compute constraint `6NP = C` (Results 9–10) are **assumed parametric forms** (the shape follows Hoffmann et al. 2022; the coefficients are free parameters; Result 9 uses equal exponents `α = β`, a special case of their fit, which has `α ≠ β`); only their elementary properties are proved.

## Results

1. (Exact bias–variance of a diagonal smoother) `R = ∑_i [σ² h_i² + (1 − h_i)² μ_i²]`. Lean: `smoother_risk`.
2. (Expected RSS) `E RSS = ∑_i (1 − h_i)² (σ² + μ_i²)`. Lean: `smoother_rss`.
3. (Mallows' C_p is unbiased; Mallows 1973; covariance-penalty form Efron 2004) `E[RSS] + 2σ² tr H − n σ² = R`. Lean: `mallows_cp_unbiased`.
4. (Projection case) If every `h_i ∈ {0,1}`, `q = ∑ h_i`, `B² = ∑ (1−h_i)² μ_i²`, `σ² > 0`: `E RSS = (n − q)σ² + B²`; `E RSS/σ² − n + 2q = q + B²/σ² ≥ q`, with equality iff `B² = 0`. (Here the expected RSS is derived, not assumed.) Lean: `mallows_cp_projection`.
5. (Ridge risk, closed form) For `λ > 0` the coordinate risk `σ² h² + (1−h)² (sθ)²` equals `(σ² s⁴ + λ² s² θ²)/(s² + λ)²`, and the in-sample risk of ridge in the model above is the sum of these. Lean: `ridge_coord_risk_closed`, `ridge_insample_risk`.
6. (Per-coordinate ridge-vs-OLS criterion in Hoerl–Kennard canonical form; the iff and the threshold are derived here. Hoerl and Kennard 1970 prove only existence, Thm 4.3, of an improving `k` for the parameter MSE with sufficient condition `k < σ²/α²_max`, and the generalized-ridge optimum `k_i = σ²/α_i²`; the in-sample coordinate statement below is not theirs) For `s ≠ 0`, `λ > 0`: ridge risk `<` least-squares risk `(= σ²)` iff `λ(s²θ² − σ²) < 2σ²s²`. Hence it is exact: for `s²θ² > σ²` ridge wins exactly for `λ < 2σ²s²/(s²θ² − σ²)` and does not win for `λ ≥` that threshold (`ridge_coord_not_lt_ols`); for `s²θ² ≤ σ²` and `σ² > 0` it wins for every `λ > 0`. Lean: `ridge_coord_lt_ols_iff`, `ridge_coord_not_lt_ols`.
7. (Ridge beats least squares) If `σ² > 0`, some `s_i ≠ 0`, `λ > 0` and `λ θ_i² < 2σ²` for all `i` with `s_i ≠ 0`, then `∑ risk(λ) < ∑ risk(0)`. Lean: `ridge_beats_ols`.
8. (Bias–variance monotonicity and degrees of freedom) For `0 < λ₁ < λ₂`, `σ² > 0`: the variance term `σ² ∑ h_i²` is non-increasing (strictly if some `s_i ≠ 0`); the squared bias `∑ (1−h_i)²(s_iθ_i)²` is non-decreasing (strictly if some `s_iθ_i ≠ 0`). Moreover `0 ≤ df(λ₁) ≤ |ι|` and `df(λ₂) ≤ df(λ₁)`, strictly if some `s_i ≠ 0`. Lean: `ridge_variance_bias_monotone`, `ridge_df_monotone`.
9. (AM–GM allocation, with attainment) For `A, B, C, N, P, α > 0` with `6NP = C`: `A N^{-α} + B P^{-α} ≥ 2√(AB)(C/6)^{-α/2}`, and the constant is the exact minimum: equality at `N = T^{1/α}`, `T = √(A/B)(C/6)^{α/2}`, `P = (C/6)/N`. Lean: `chinchilla_amgm_opt`, `chinchilla_amgm_attained`.
10. (Elementary, assumed form) In `L(P) = E0 + A N^{-α} + B P^{-β} + σ² df/N` with positive terms, `L > E0 + σ² df/N` and `L` strictly decreases in `P`; in `R(df) = E0 + B2 + σ² df/N`, `R(df₂) − R(df₁) = σ²(df₂ − df₁)/N > 0` for `df₁ < df₂`. Lean: `three_axis_err_floor`, `noise_overfit_regime`.

## Proofs

1. Per coordinate, `h(μ+ε) − μ = hε − (1−h)μ`, so its square is `h²ε² − 2h(1−h)μ ε + (1−h)²μ²`; take expectations using `Eε = 0`, `Eε² = σ²`, `∑p = 1`, and sum over coordinates.
2. `(μ+ε) − h(μ+ε) = (1−h)(μ+ε)`; square and take expectations.
3. Subtract: `E RSS − R = ∑ σ²[(1−h_i)² − h_i²] = σ²(n − 2∑h_i)`.
4. For `h ∈ {0,1}`, `(1−h)² = 1 − h`, so `E RSS = (n − q)σ² + B²`; divide by `σ² > 0`.
5. `1 − s²/(s²+λ) = λ/(s²+λ)`; combine over the common denominator.
6. With `h0 = 1` (`s ≠ 0`) the least-squares coordinate risk is `σ²`. By 5, `risk(λ) − σ² = λ[λs²θ² − σ²(2s² + λ)]/(s²+λ)²`; for `λ > 0` its sign is that of `λ(s²θ² − σ²) − 2σ²s²`.
7. `λ(s²θ² − σ²) ≤ λ s²θ² < 2σ²s²` coordinatewise; sum, with one strict coordinate.
8. `s²/(s²+λ)` is non-increasing in `λ`, strictly when `s ≠ 0`; `1 − h = λ/(s²+λ)` is non-decreasing, strictly when `s ≠ 0`. Squares preserve order on `[0,1]`.
9. AM–GM on the two terms and `N P = C/6` gives the bound. For attainment, with `r = (C/6)^{α/2}`, `T = (√A/√B) r`, `N^α = T`, `P = (C/6)/N`: `A N^{-α} = A/T = √(AB)/r` and `B P^{-α} = B T/r² = √(AB)/r`; the sum is `2√(AB)/r`.
10. Monotonicity of `x ↦ x^{-β}` and positivity.

## Novelty and prior work

All results are known: Mallows 1973 (C_p), Efron 2004 (covariance penalties; unbiasedness of the C_p-type estimate for linear smoothers), Hoerl and Kennard 1970, Thm 4.3 (existence of an improving ridge penalty for the parameter MSE; the in-sample per-coordinate iff and the sufficient condition `λθ_i² < 2σ²` are derived here from the definitions, not taken from them), Hastie–Tibshirani–Friedman 2009, §3.4 and §7.5 (ridge, effective degrees of freedom, C_p), Hoffmann et al. 2022 and Kaplan et al. 2020 (the parametric scaling forms). `novelty = known`. The repository module `Formal/Stats/RidgeCapacity.lean` (catalogue entry `ridge-loo-capacity-barriers`, theorem `hat_df_monotone_bounds`) already contains a ridge degrees-of-freedom monotonicity statement; `ridge_df_monotone` here overlaps it.

Search record (2026-12-06): arXiv API query `all:"ridge regression" AND all:"effective degrees of freedom" AND all:"Mallows"` returned nothing relevant; Mathlib grep for `Mallows`, `ridge regression`, `antithetic` finds no Cp, Efron covariance-penalty or Hoerl–Kennard statement; GitHub code search (`gh search code`, language Lean) for "ridge regression" and "mallows" found a ridge-rate development in `Jiyuan-Tan/CausalSmith` (`Causalean/ML/Ridge.lean`) and an unrelated Mallows metric, but no C_p unbiasedness or Hoerl–Kennard criterion. No earlier Lean treatment of these statements found; the search may be incomplete. No novelty claim is made.

## Verification

* Lean: [NoiseScaling.lean](../../formal/Formal/Stats/NoiseScaling.lean), namespace `Formal.Stats.NoiseScaling`; it imports `Formal.Stats.CRNVariance` for the finite expectation.
* Python (`solved/noise_scaling.py`, `tests/test_noise_scaling.py`, `Fraction` only): risk and RSS are computed by enumerating all joint noise outcomes (two-point laws, a dependent-coordinate law, and a three-point law) and compared with Results 1–4; ridge coordinate risks against the closed form of Result 5; monotonicity of variance, bias and df over a grid of penalties; the per-coordinate criterion against direct risk comparison on 400 random rational instances (both outcomes occur), plus the tie case; the AM–GM floor is attained at the exact rational point `N = 4`, `P = 2` for `A = 4, B = 1, α = 2, C = 48` and every other rational split is at least as large.

## Scope and limitations

Finite probability space, finite index set, diagonal (SVD) form; the SVD reduction is not formalized. In-sample (prediction-at-training-design) risk only, not out-of-sample estimation risk of `θ`. The scaling-law forms are assumptions; nothing here supports a claim about any trained model.
