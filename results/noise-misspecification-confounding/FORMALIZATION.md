# Formalization notes: `noise-misspecification-confounding`

- **Module:** [`formal/Formal/Stats/NoiseConfounding.lean`](../../formal/Formal/Stats/NoiseConfounding.lean)
- **Bridge module:** [`formal/Formal/Stats/NoiseConfounding/Bridge.lean`](../../formal/Formal/Stats/NoiseConfounding/Bridge.lean) (imported by the main module)
- **Namespace:** `Formal.Stats.NoiseConfounding`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

All laws are general probability measures (`MeasureTheory`): `P` on `𝒳 × ℝ` with `|Y| ≤ b` almost surely, and `f*` is a version of the conditional expectation `E[Y | X]` (`IsRegFn P f` means `f ∘ fst =ᵐ P[snd | σ(fst)]`). `bayesNoise P f = ∫ (y - f x)² dP`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| Lemma 0 | `lemma0`, `lemma0_prod` | `IsRegFn P f`, `|Y| ≤ b` a.e., predictor `F d x` jointly measurable with `(F d x)²` integrable for `P ⊗ ν` (data `d ~ ν` independent of the fresh pair): `E (Y - fhat(X))² = σ² + E ‖fhat - f*‖²_{L²(P_X)}` (iterated and product-integral forms). |
| Lemma 0, `E[LOO_n] = σ² + E‖fhat_{n-1} - f*‖² ≥ σ²` | `loo_term_expectation`, `loo_expectation`, `loo_expectation_ge_noise` | `n + 1` i.i.d. pairs (`Measure.pi`), learner `A : (Fin n → 𝒳 × ℝ) → 𝒳 → ℝ` applied to the other `n` points in order; each LOO term has expectation `σ² + E‖A - f*‖²` (same for every `i`), so `E[LOO_{n+1}] = σ² + E‖fhat_n - f*‖²`. |
| Prop E | `propE`, `loo_propE` | Two predictors on the same data: risk difference equals excess-risk difference (also for the expected LOO risks of two learners). |
| Thm C (Lemma C0) | `C0_bound`, `pred_abs_le`, `nrm_solve_le`, `nrm_mulVec_le` | Positive semidefinite `K_A, K_B` on `N` points, entries within `ε`, `|k_A| ≤ κ`, `|y| ≤ b`, penalty `N λ`: `|k_Aᵀ(K_A+NλI)⁻¹y - k_Bᵀ(K_B+NλI)⁻¹y| ≤ b ε (1/λ + κ/λ²)`; `|k ᵀ(K+NλI)⁻¹ y| ≤ κ b/λ`. |
| Thm C (deterministic LOO) | `loo_diff_bound` | PSD `K_A, K_B` on `n ≥ 2` points, entrywise distance `ε`, entries `≤ κ`: `|LOO_A(λ) - LOO_B(λ)| ≤ 2 b² ε (λ+κ)²/λ³` (`looRidge`, penalty `(n-1)λ`). |
| Thm C (Hoeffding step) | `kernel_entry_tail`, `bank_good_event` | One kernel entry: `P(|k_m - k| > ε) ≤ 2 exp(-2mε²/(2κ)²)`; all `n(n+1)/2` entries (union over `Sym2 (Fin n)`) within `ε = κ√(2 log(2n(n+1)/δ)/m)` except with probability `δ/2`. |
| Thm C | `thmC_agreement` | Fixed data `|y_a| ≤ b`, `λ > 0`, `n ≥ 2`, `κ > 0`, `δ ∈ (0,1]`, two independent banks (any feature spaces, laws, measurable features with `|ψ(x;w)ψ(x';w)| ≤ κ`) with the same limiting kernel `k` (hypotheses `hk₁, hk₂`): with probability `≥ 1 - δ` over the banks, `|LOO_A - LOO_B| ≤ 2b²(ε₁+ε₂)(λ+κ)²/λ³`. |
| Thm B (invariance) | `diagnostic_law_invariant`, `no_diagnostic_separates` | `T : 𝒳 → 𝒯` measurable, `P₁, P₂` with the same law of `(T(X), Y)`, any bank law, any measurable diagnostic of `((T(x_i), y_i)_i, bank)`: the output law (and hence every output event probability) is the same under `P₁^n ⊗ ρ` and `P₂^n ⊗ ρ`, for every `n`. |
| Thm B (`σ_T²`) | `sigmaT_decomp`, `sigmaT_eq_iff` | `E (Y - E[Y|T])² = σ² + E (f*(X) - E[f*(X)|T])² ≥ σ²`, with equality iff `f*(X)` is a.s. equal to a `σ(T)`-measurable function. |
| Thm B (construction) | `hidden_coordinate_confounding`, `hidLaw_reg` | `X = (U,V)`, `T = U`; `P₂: Y = h(U) + sV + E`, `P₁: Y = h(U) + ε` with `ε` independent of `X` and distributed as `sV' + E`; `h`, `V`, `E` bounded, `V`, `E` centred, arbitrary laws. Same `(T,Y)` law; explicit regression functions; `σ²(P₂) = E e²`, `σ²(P₁) = s² E v² + E e²`. |
| Thm A (claim) | `thmA_mixture_lower` | `PX` with measurable `cell : 𝒳 → Fin M`, `PX(cell = c) = 1/M`, `b`, `q ∈ [0,1]`, any bank law `ρ`, any measurable event `A` of (sample, bank): `P_0^n ⊗ ρ(A) ≤ E_θ P_θ^n ⊗ ρ(A) + n(n-1)/(2M)`, with `P_0`, `P_θ` as in the manuscript (`P0`, `Pq`). |
| Thm A (family facts) | `Pq_regression`, `P0_regression`, `family_gap`, `Pq_isProb`, `P0_isProb` | `f*_θ = b(2q-1)θ_{cell}` is a version of `E[Y|X]`, `σ²(P_θ) = 4b²q(1-q)`, `σ²(P_0) = b²`, gap `b²(2q-1)²`. |
| Thm A (corollary) | `thmA_corollary` | If a measurable diagnostic satisfies `P_0^n(|s - b²| < a²/2) ≥ 1 - δ`, then `E_θ P_θ^n(|s - σ²(P_θ)| < a²/2) ≤ δ + n(n-1)/(2M)`, `a² = b²(2q-1)²`. |
| T1 | `T1_noise_limited_not_certifiable` | `n`, `M` with `τ > 0`, `τ < a_f²(M-n)/(4M)`; `F` any jointly measurable fit on (sample, bank); `A` a measurable event; soundness `P_θ(A ∩ {excess_θ(F) > τ}) ≤ δ` for every `θ` (excess risk is the `[0,∞]`-valued `∫⁻ ofReal((F - f*_θ)²) dPX`): `P_0(A) ≤ δ + exp(-(M-n)/8) + n(n-1)/(2M)`. Includes the binomial tail (`chernoff_count`, `binom_tail_count`, `pointwise_tail`) and handles fits that are not constant on cells. |
| T1 (exception) | `T1_trivial_exception` | If the risk is at most `τ` then `R - σ² ≤ τ`. |
| T0 | `T0_excess_lower`, `bayesNoise_le_risk`, `bayesNoise_le_risk_fixed` | `σ² ≤ R(g)` for data-independent `g` (Lemma 0), hence `E(model) ≥ R(model) - R(g)`. |
| D1 | `bayesNoise_le_risk`, `loo_expectation_ge_noise`, `D1_sample_split` | In expectation (Lemma 0 / LOO) and the sample-split bound: for `L` fixed clipped predictors on `n₂` i.i.d. test points, with probability `≥ 1 - δ`, `σ² ≤ MSE_ℓ + 4b²√(log(L/δ)/(2n₂))` simultaneously for all `ℓ`. |
| D3 (i), (ii) | `D3_identity_lipschitz`, `IsNN`, `measurable_NN` | Homoscedastic `Var(Y|X) = s2`, labels in an interval of length `R`, labels conditionally independent given the design (kernel model), arbitrary design law (atoms and ties allowed), any measurable index map `N` with `N x i ≠ i` (the nearest-other-point map with ties to the lowest index is measurable: `measurable_NN`): `E σ̂² = s2 + (1/2n) E Σ_i (f(X_i) - f(X_{N(i)}))² ≥ s2`; if `f` is `L`-Lipschitz and `D` is integrable, `E σ̂² ≤ s2 + (L²/2) E D`. |
| D3 (iii) | `mcdiarmid_mgf`, `mcdiarmid_lower_tail`, `indeg_le_of_kissing`, `nnVarC_bounded_diff`, `D3_concentration`, `D3_concentration_slack`, `D3_upper_certificate`, `nnDistC_bounded_diff`, `D3_combined`, `kissing_le_pow`, `kissing_hyp_pow` | Atomless `X` (`P(X = b) = 0`), labels in an interval of length `R`, `γ` any bound on the size of a finite set of unit vectors with pairwise distances `≥ 1` (kissing-number hypothesis), `n ≥ 2`: a point is the nearest neighbour of at most `γ` others when the inputs are distinct; the clipped estimator has bounded differences `(1+2γ)R²/(2n)` on distinct-input configurations; McDiarmid (proved here on an injective domain, atomless inputs) gives `P(σ̂² - E σ̂² < -t) ≤ exp(-8nt²/((1+2γ)²R⁴))`, i.e. slack `t = (1+2γ)R²√(log(1/δ)/(8n))` at level `δ`; if `σ² ≤ E σ̂²` then `σ² ≤ σ̂² + t` except with probability `δ`. `kissing_le_pow` proves the volume bound: a finite set of unit vectors with pairwise distances `≥ 1` in a `d`-dimensional inner product space has at most `3^d` elements, so `γ = 3^d` is admissible (`kissing_hyp_pow`). `D3_combined`: the two-sided interval `σ̂² - t - (L²/2)(D + t_D) ≤ σ² ≤ σ̂² + t` at three levels `δ/3` (second McDiarmid on the truncated `D`, support diameter `Δ`), given D3 (i), (ii) for the sample law as hypotheses (`hE1`, `hE2`). |
| i.i.d. bridge | `iid_bridge` (Bridge module), `pi_kernel_hyps` | `(P_X ⊗ κ)^n` mapped to (design, labels) equals `P_X^n ⊗ η` with `η x = ⨂ κ(x_i)` a Markov kernel (built from the representation of `κ` by a measurable map of a uniform variable; disintegration `P = P_X ⊗ P.condKernel`). |
| T3 (i.i.d. sample) | `T3_matched_pairs_iid` | T3 for `n` i.i.d. pairs from `P`, hypotheses on `P.condKernel` holding `P_X`-a.e. (conditional mean `f`, constant conditional variance, labels in an interval). |
| D3 (i), (ii) (i.i.d. sample) | `D3_identity_lipschitz_iid` | `E σ̂² = s2 + (1/2n) E Σ (f(X_i) - f(X_{N(i)}))² ≥ s2` and the Lipschitz upper bound, for the i.i.d. sample law and the nearest-neighbour map `nnIdx`. |
| D3 combined (i.i.d. sample) | `D3_combined_iid`, `D3_upper_certificate_iid` | The two-sided interval and the upper certificate for the i.i.d. sample, with `σ² ≤ E σ̂²` and `E σ̂² ≤ σ² + (L²/2) E D` derived (no `hE1`/`hE2` hypotheses). |
| T3 |`T3_matched_pairs`, `pair_interval_fibre`, `pair_mean`, `indep_pairs` | Homoscedastic noise, labels in an interval of length `R`, `f` `L`-Lipschitz, disjoint pairs chosen as measurable functions of the design: with probability `≥ 1 - 2δ`, `qbar - t - S_L ≤ s2 ≤ qbar + t`, `t = R²√(log(1/δ)/(8K))`, `S_L = (L²/2K)Σρ_j²`. |
| T3 (critical constant) | `l_crit_iff` | `L²S/(2K) ≤ budget ↔ L ≤ √(2K·budget/S)` (proof as in the downstream `Arah.NoiseBounds`). |
| T4 | `thmA_corollary`, `T1_noise_limited_not_certifiable` | Not a separate theorem: its content (no data-driven check of a Lipschitz/smoothness assumption can be uniform) is the corollary of Theorem A and T1 above. |
| T5 | `T5_replicate_lower_bound` | Replicate triples `(item, y, y')` with the same label kernel: `E q = E Var(Y|I) ≤ E (Y - h(I))²` for every finite-risk `h` (in particular any `h' ∘ g`), and with probability `≥ 1 - δ`, `R(h) ≥ qbar - R²√(log(1/δ)/(8B))`. |
| T6 | `T6_pair_variance`, `T6_pairs_needed`, `plan_pairs_193` | `E q = σ²`, `Var q = (E e⁴ + σ⁴)/2` for bounded centred i.i.d. noise; `z√(Var q/B)/σ² ≤ w ↔ B ≥ ((κ+1)/2)(z/w)²`; `⌈2(1.96/0.2)²⌉ = 193`. |
| T3, T5 (Hoeffding step) | `hoeffding_avg` | Independent `q_1..q_K` with values in `[0, B]` a.s. on a probability space: each one-sided tail of `avg(q_j - E q_j)` at `t ≥ 0` is at most `exp(-2Kt²/B²)` (via Mathlib's sub-Gaussian Hoeffding). |
| T7 | `T7_verdict_valid`, `T7_error_allocation` | If `R_lo ≤ R ≤ R_up`, `Lo ≤ σ² ≤ U`: the rule never returns `inconsistent`, `misspecified ⇒ E > τ`, `noise_limited ⇒ E ≤ τ`; error allocation with per-bound failure probability `ε`: the probability that the returned verdict is wrong is `≤ 2ε` (`2δ/3` for `ε = δ/3`), as in the manuscript. |

## Modelling assumptions taken as hypotheses

- Lemma 0 / LOO: the predictor is jointly measurable with `(F d x)²` integrable for the product law (otherwise both sides are infinite and the real-valued statement is vacuous); `E` under the independent product is written as an iterated integral (`lemma0`) and as a product integral (`lemma0_prod`).
- `T3_matched_pairs` and `D3_identity_lipschitz` are stated for the design-then-kernel model with hypotheses holding `μX`-almost everywhere; the `_iid` corollaries transport them to the i.i.d. sample law via `iid_bridge`. `D3_combined` and `D3_upper_certificate` keep their explicit expectation hypotheses; the `_iid` versions derive them.
- Theorem C: the two banks have the same limiting kernel as a hypothesis (`hk₁`, `hk₂`); `n ≥ 2`, `κ > 0`, `0 < δ ≤ 1`.
- D1 sample split: the `L` fitted predictors are treated as fixed (conditioning on the first split); they are clipped to `[-b, b]` by hypothesis `|g_ℓ| ≤ b`.
- Theorem B construction: bounded `h`, `V`, `E` (the Gaussian version of the manuscript is unbounded and not covered; the Rademacher analogue is the special case of centred two-point `V`, `E`).

## Corrections and precisions found while formalizing

- **T7 allocation** (no correction needed): for a fixed law only one kind of verdict can be wrong, so the probability of a wrong verdict is at most `2δ/3 ≤ δ` as stated in PROOF.md (`T7_error_allocation`).
- **Theorem C union bound.** The `2n(n+1)/δ` in `ε_j` accounts for the `n(n+1)/2` unordered pairs; summing over ordered pairs would exceed the budget `δ/2` per bank. The formalization indexes by `Sym2 (Fin n)`.
- **Theorem A / T1** hold for every `q ∈ [0,1]` (the manuscript takes `q ∈ (1/2, 1]`); for T1 the model need not be constant on cells (the cell error is controlled through `e_c(+) + e_c(-) ≥ 2a²/M`), and `n < M` is implied by `0 < τ < a_f²(M-n)/(4M)`.
- **Lemma 0** needs a finite second moment of the predictor for the real-valued statement.

## Not formalized

- The exact kissing numbers `2, 6, 12` (`d = 1, 2, 3`) are not proved; the volume bound `γ_d ≤ 3^d` is (`kissing_le_pow`), and `γ` is otherwise a hypothesis of the D3 (iii) theorems.
- D3 (iii) as written in PROOF.md applies McDiarmid directly, but bounded differences fail on configurations with repeated inputs; the formalization therefore proves McDiarmid on an injective domain (atomless inputs, almost-sure distinctness) and clips the labels to the interval so that the estimator is bounded everywhere.
- D2 (cited rates), the `O(n^{-2/d})` nearest-neighbour rate (cited from memory), T6's normal approximation as a finite-sample statement, simulations, the proportional-regime remark, and Bousquet-Elisseeff stability for true LOO deviations (explicitly not claimed in PROOF.md).

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms` in a scratch file). The generated audit is `formal/FormalTests/Axioms.lean` once the entry is registered.
