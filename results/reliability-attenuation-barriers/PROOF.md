# Reliability attenuation, optional stopping for finite filtrations, and e-value inequalities

## Setting

- Part A (reliability): between-target variance `σ_b² > 0`, within-replicate variance `σ_w² > 0`, `ρ = σ_b²/(σ_b²+σ_w²)`, `ICC(1,k) = σ_b²/(σ_b² + σ_w²/k)`.
- Part B (attenuation): a finite probability space `(Ω,p)`; `Y_obs = Y_true + ε` with `Cov(Y_true,ε) = Cov(Ŷ,ε) = 0`, `Var(Y_true) > 0`, `Var(Ŷ) > 0`; `ρ_Y = Var(Y_true)/(Var(Y_true)+Var(ε))`. The zero-covariance conditions are modelling assumptions.
- Part C (stopping): a finite measure space `(Ω,p)` with `p ≥ 0`, an observed process `Y_0,…,Y_T` generating the filtration `ℱ_t = σ(Y_0,…,Y_t)` (an event is `ℱ_t`-measurable iff membership depends only on `Y_0…Y_t`), a process `M_0,…,M_T`. `M` is a supermartingale if `Σ_{ω∈S} p M_{t+1} ≤ Σ_{ω∈S} p M_t` for every `ℱ_t`-measurable `S` and `t < T`. A stopping time is `τ : Ω → {0,…,T}` with `{τ > t} ∈ ℱ_t` for every `t < T`.
- Part D (e-values): strictly positive probability vectors `P, Q` on a finite set; an e-value is `E ≥ 0` with `Σ P E ≤ 1`.
- Part E: independent stages (a modelling assumption).

## Results

1. (Brown 1910; Spearman 1910; Shrout–Fleiss 1979.) `Formal.Stats.Reliability.spearman_brown_icc_inversion`. For `k ≥ 1`: `ICC(1,k) = kρ/(1+(k−1)ρ)`; for `ρ* ∈ (0,1)`, `ICC(1,k) ≥ ρ* ⟺ k ≥ ρ*(1−ρ)/(ρ(1−ρ*))`; increments `ρ(1−ρ)/((1+(k−1)ρ)(1+kρ)) > 0` and strictly decreasing in `k`.
2. (Spearman 1904 attenuation.) `Formal.Stats.Reliability.assay_noise_r2_ceiling`. `Var(Y_obs) = Var(Y_true)+Var(ε)`; `R²(Ŷ,Y_obs) = ρ_Y R²(Ŷ,Y_true) ≤ ρ_Y`; `R²(Y_true,Y_obs) = ρ_Y` (so the ceiling is attained by `Ŷ = Y_true`); if `E[ε] = 0`, `E(Ŷ−Y_obs)² = E(Ŷ−Y_true)² + Var(ε) ≥ Var(ε)`.
3. (Doob 1953, Ch. VII; Williams 1991, Thm 10.10.) `Formal.Stats.Reliability.optional_stopping_bounded`. For a supermartingale `M` and any stopping time `τ`: `Σ p M_τ ≤ Σ p M_0`. No nonnegativity or normalization of `p` is needed.
4. (Ville 1939; Doob 1953.) `Formal.Stats.Reliability.ville_maximal_inequality`. For `M ≥ 0` a supermartingale of its own natural filtration, `c > 0`: with `τ_c` the first index with `M_t ≥ c` (else `T`), `Σ p M_{τ_c} ≤ Σ p M_0` and `p(∃ t ≤ T, M_t ≥ c) ≤ Σ p M_0 / c`. The horizon is finite; the infinite-horizon form is not formalized.
5. (Grünwald–de Heide–Koolen 2024; Ramdas et al. 2023.) `Formal.Stats.Reliability.evalue_gro_and_mixture_regret`. (i) Convex mixtures of e-values are e-values; (ii) products of e-values on a product space with product law are e-values; (iii) every positive e-value has `Σ Q ln E ≤ KL(Q‖P)`, attained by `E* = Q/P`; (iv) for positive e-values `E_m` and `w_m > 0`: `Σ Q ln E_m + ln w_m ≤ Σ Q ln(Σ_k w_k E_k) ≤ KL(Q‖P)`.
6. (Armitage–McPherson–Rowe 1969 for the phenomenon.) `Formal.Stats.Reliability.peeking_pvalue_inflation`. For two independent stages each rejecting with probability `α ∈ (0,1)`, the probability that at least one rejects is `2α − α² > α`. This is arithmetic on independent stages, not a statement about general sequential designs.

## Proofs

1. Algebra: `σ_b²/(σ_b²+σ_w²/k)` with `σ_w² = σ_b²(1−ρ)/ρ` gives `kρ/(1+(k−1)ρ)`; the inversion is cross-multiplication with positive denominators; the increment is a difference of fractions.
2. Expand variances and covariances using the zero-covariance assumptions; `R²(Ŷ,Y_obs) = Cov(Ŷ,Y_true)²/(Var Ŷ · (Var Y_true + Var ε))`. The MSE identity expands `(Ŷ−Y_true−ε)²`, the cross term vanishes since `Cov(Ŷ−Y_true, ε) = 0` and `E ε = 0`.
3. Write `M_τ = M_0 + Σ_{t<T} 1{τ>t}(M_{t+1} − M_t)` (telescoping). The set `{τ > t}` is `ℱ_t`-measurable, so each summand has non-positive `p`-integral by the supermartingale inequality; summing gives the claim.
4. Take `Y = M`. The event `{τ_c > t} = {M_s < c for all s ≤ t}` is determined by `M_0,…,M_t`, so `τ_c` is a stopping time and Result 3 gives `Σ p M_{τ_c} ≤ Σ p M_0` (the Lean proof is a direct induction on the stopped process). On `E = {∃ t, M_t ≥ c}` we have `M_{τ_c} ≥ c`, and `M ≥ 0` elsewhere, so `c·p(E) ≤ Σ_E p M_{τ_c} ≤ Σ p M_{τ_c} ≤ Σ p M_0`.
5. (i), (ii): swap finite sums (Fubini). (iii) `Σ Q ln E = KL(Q‖P) + Σ Q ln(E P/Q) ≤ KL(Q‖P) + ln Σ P E ≤ KL(Q‖P)` by Jensen (concavity of `ln`) and `Σ P E ≤ 1`; equality at `E = Q/P`. (iv) `E_mix ≥ w_m E_m` pointwise and (iii) for `E_mix`.
6. Independence: `P(no rejection) = (1−α)²`.

## Novelty and prior work

All results are known; the entry is a finite-space formalization.
- Results 1, 2: classical psychometrics.
- Results 3, 4: classical martingale theory; here proved on finite filtrations. The earlier text called the first-passage statement "Doob's optional stopping theorem"; Result 3 now proves the statement for general bounded stopping times, and Result 4 is the first-passage specialization and maximal inequality.
- Result 5: GRO and mixture regret are standard in the e-value literature. A previous source link (`10.1093/jrsssb/qkae036`) pointed to an unrelated paper and has been replaced by "Safe testing" (`10.1093/jrsssb/qkae011`).
- Result 6: classical (Armitage et al. 1969).
Novelty: known.

## Verification

- Lean: `Formal.Stats.Reliability` (imports `Formal.Stats.Divergence`).
- Python (`solved/reliability.py`, `tests/test_reliability.py`, `tests/test_anytime_evalue.py`): exact rational Spearman–Brown and attenuation; enumeration of ALL stopping times on small trees (via `solved.anytime_evalue.ville_and_stopping_audit`) for martingales and strict supermartingales; first-passage Ville check; enumeration of rejection patterns for peeking at `k` independent stages against `1−(1−α)^k` and the Bonferroni bound `kα`; float checks of the GRO inequalities as sanity checks only.

## Scope and limitations

- Finite spaces, finite horizon. No infinite-horizon Ville inequality, no continuous time.
- Result 3 is stated for the filtration generated by an observed process `Y`; nothing is claimed for filtrations not of this form (on a finite space every filtration is of this form after choosing `Y_t` = the atom indicator).
- Peeking inflation is computed only for independent stages.
