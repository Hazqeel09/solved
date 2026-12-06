# Feynman–Kac normalizer identity and finite-space importance-sampling, ESS and tempering bounds

Scope note. Only Result 1 concerns the Feynman–Kac recursion. Results 2–9 are finite-space statements about
importance sampling, effective sample size, Rényi-2 divergence along a tempering curve, i.i.d. sample
averages and conditional variance; they are tools used in the analysis of SMC samplers, but nothing here
formalizes a sequential Monte Carlo algorithm, resampling schemes beyond i.i.d. draws, or SMC convergence.
(The catalogue id keeps the word "barriers" for historical reasons.)

## Setting

- All state spaces `α` are finite (Lean: `[Fintype α]`). A *distribution* is `p : α → ℝ`, `p ≥ 0`, `Σ p = 1`.
  Expectation `E_p[f] = Σ p f`, `Var_p(f) = E_p[(f − E_p f)²]`. `KL(q‖p) = Σ q ln(q/p)`,
  `χ²(q‖p) = Σ p (q/p − 1)²`, and for `p > 0` the Rényi-2 divergence `D_2(q‖p) = ln Σ q²/p = ln(1 + χ²(q‖p))`;
  `relESS(q‖p) = 1/(1 + χ²(q‖p)) = e^{−D_2}`.
- Feynman–Kac model: `μ₀` a distribution on `α`, potentials `G_t : α → ℝ_{>0}`, Markov kernels `M_t(x, ·)`
  (`M_t ≥ 0`, rows sum to 1). `γ_0 = μ₀`, `γ_{t+1}(y) = Σ_x γ_t(x) G_t(x) M_t(x, y)`, `η_t = γ_t/Σγ_t`,
  `Z_t = Σ_x η_t(x) G_t(x)`.
- Kish effective sample size of weights `w ∈ ℝ_{≥0}^N` with `S = Σ w > 0`: `ESS(w) = S²/Σ w_i²`;
  `CV²(w) = (1/N) Σ (w_i/(S/N) − 1)²`.
- Gibbs tempering curve: `p₀ > 0` a distribution, `U : α → ℝ`, `P_γ ∝ p₀ e^{−γU}`.
- No modelling assumptions are made: every statement below is a mathematical statement about these finite
  objects.

## Results

1. **Feynman–Kac telescoping identity** (Del Moral 2004, Ch. 2 for the general recursion; the finite
   statement here is elementary). For all `t`: `Σ_x γ_t(x) > 0` and `Σ_x γ_t(x) = Π_{k<t} Z_k`; and
   `Σ η_t = 1`, `η_{t+1}(y) = Σ_x (η_t(x) G_t(x)/Z_t) M_t(x,y)`. Lean: `fk_telescoping_normalizer`.
2. **Kish ESS** (Kish 1965). `1 ≤ ESS(w) ≤ N`; `ESS(w) = N/(1 + CV²(w))`; `ESS(w) = N` iff all `w_i = S/N`;
   `ESS(w) = 1` iff all but one `w_j` vanish. Lean: `empirical_ess_bounds`.
3. **Chi-square and Rényi-2 tensorization for product laws** (standard; e.g. the multiplicativity of
   `1 + χ²` under products). For `P_t > 0`, `Q_t` distributions and product laws `P^⊗T(x) = Π P_t(x_t)`:
   `1 + χ²(Q^⊗T‖P^⊗T) = Π_t (1 + χ²(Q_t‖P_t))`, `D_2(Q^⊗T‖P^⊗T) = Σ_t D_2(Q_t‖P_t)`,
   `relESS(Q^⊗T‖P^⊗T) = exp(−Σ_t D_2(Q_t‖P_t))`; and if every `D_2(Q_t‖P_t) ≥ δ` then
   `relESS ≤ exp(−δT)`. Lean: `product_law_chi2_tensorization`. This is the case of importance sampling
   with an independent per-coordinate proposal; it is not a statement about general SIS with Markov-kernel
   proposals.
4. **Finite-sample `L¹` lower bound for importance sampling** (a Chebyshev/union-bound argument in the spirit of
   Chatterjee–Diaconis 2018, §1 and Thm 1.1 (converse part); *not* their theorem). For `p > 0`, `q` distributions
   on `α`, `N ≥ 1` (Lean also allows `N = 0` with the convention `1/0 = 0`), `t > 0`; `L = e^{KL(q‖p) − t}`, `A_L = {x : q(x)/p(x) ≥ L}`, `V_q = Var_q(ln(q/p))`,
   `Ẑ_N(x_1..x_N) = (1/N) Σ_i (q/p)(x_i) 1_{A_L}(x_i)` with `x_i` i.i.d. `p`:
   (a) `q(A_L) ≥ 1 − V_q/t²`; (b) `P^⊗N(no x_i ∈ A_L) ≥ 1 − N e^{t − KL(q‖p)}`;
   (c) `E|Ẑ_N − q(A_L)| ≥ max(0, 1 − V_q/t²) · max(0, 1 − N e^{t−KL(q‖p)})`.
   Lean: `finite_sample_is_l1_lower_bound`.
5. **Rényi-2 cost along a Gibbs tempering curve.** If `Var_{P_γ}(U) ≤ V` for all `γ`: (a) `D_2(P_{γ+Δ}‖P_γ) ≤ VΔ²`
   for `Δ ≥ 0`; (b) for `T ≥ 1`, `β ≥ 0` and uniform spacing `β/T`, `Σ_{k<T} D_2(P_{(k+1)β/T}‖P_{kβ/T}) ≤ Vβ²/T`.
   (The identity `D_2(P_{γ+Δ}‖P_γ) = Λ(γ+2Δ) + Λ(γ) − 2Λ(γ+Δ)` with `Λ` the cumulant function of `U`,
   and the bound `Λ'' = Var ≤ V`, are standard exponential-family facts; cf. Sivak–Crooks
   2012 for the thermodynamic-length context.) Lean: `tempering_renyi2_variance_bound`.
6. **Schedule lower bound, attainment and uniqueness** (Cauchy–Schwarz). For `v_t > 0` (`t < T`, `T ≥ 1`) and
   `Δ_t` with `Σ Δ_t = β`: `Σ v_t Δ_t² ≥ β²/Σ v_t⁻¹`, with equality iff `Δ_t = β v_t⁻¹/Σ_j v_j⁻¹` for all `t`;
   that schedule sums to `β`. Lean: the third conjunct of `tempering_renyi2_variance_bound` (bound) and
   `inverse_variance_schedule_unique_optimum` (attainment, uniqueness).
7. **i.i.d. sample average** (the variance of a multinomial resample mean). For `w` a distribution on `Fin N`,
   `M ≥ 1` i.i.d. draws, `f̂ = (1/M) Σ f(X_i)`: `E[f̂] = E_w f` and `Var(f̂) = Var_w(f)/M`. Lean:
   `multinomial_resampling_variance`.
8. **Law of total variance / Rao–Blackwell** (Rao 1945; Blackwell 1947). For `p ≥ 0` a distribution, `T : α → γ`,
   `f̂ = E_p[f | T]`: `E_p f̂ = E_p f`, `Var_p f = Var_p f̂ + E_p[(f − f̂)²]`, `Var_p f̂ ≤ Var_p f`. Lean:
   `rao_blackwell_variance_drop`.
9. **Importance-sampling normalizer.** For `p > 0` a distribution, `g` with `Z = E_p g > 0`, `q = pg/Z`, `N ≥ 1`
   and `Ẑ_N = (1/N) Σ g(X_i)`: `E[Ẑ_N] = Z`, `Var(Ẑ_N)/Z² = χ²(q‖p)/N`, and for `ε > 0`
   `Var(Ẑ_N)/Z² ≤ ε² ⇔ χ²(q‖p)/ε² ≤ N`. Lean: `is_normalizer_variance_identity`.

## Proofs

1. `Σ_y γ_{t+1}(y) = Σ_x γ_t(x) G_t(x) Σ_y M_t(x,y) = Σ_x γ_t(x) G_t(x) = (Σ γ_t) · Σ_x η_t(x) G_t(x) = (Σγ_t) Z_t`.
   Induct from `Σγ_0 = 1` (positivity: `G_t > 0` and the mass is positive). The recursion for `η` follows by dividing
   `γ_{t+1}(y) = Σ_x γ_t(x)G_t(x)M_t(x,y)` by `Σγ_{t+1} = (Σγ_t) Z_t`.
2. Cauchy–Schwarz gives `S² ≤ N Σ w_i²` (`ESS ≤ N`, equality iff `w` constant); `Σ w_i² ≤ S²` for `w ≥ 0`
   (`ESS ≥ 1`, equality iff one nonzero entry). Expanding `CV²` gives `Σ w_i² = (S²/N)(1 + CV²)`.
3. `Σ_x Q^⊗T(x)²/P^⊗T(x) = Π_t Σ_{x_t} Q_t(x_t)²/P_t(x_t)` (sum of a product over a product space); take
   logarithms for `D_2` and invert for `relESS`. If each `D_2 ≥ δ`, then `Σ D_2 ≥ δT` and `exp` is monotone.
4. (a) Chebyshev under `q` for `X = ln(q/p)`, whose `q`-mean is `KL(q‖p)` and `q`-variance `V_q`: the complement
   of `A_L` is `{X < KL − t}`, with `q`-mass `≤ V_q/t²`. (b) Each `x_i ∈ A_L` has probability
   `p(A_L) = Σ_{A_L} p ≤ Σ_{A_L} q/L ≤ 1/L = e^{t−KL}`,
   hence `P(some x_i ∈ A_L) ≤ N e^{t−KL}` by a union bound. (c) On the event that no `x_i` lands in `A_L`,
   `Ẑ_N = 0`, so `|Ẑ_N − q(A_L)| = q(A_L)`. Taking expectations, `E|Ẑ_N − q(A_L)| ≥ q(A_L) · P(no x_i ∈ A_L)`, and
   (a), (b) give the product of the two `max(0, ·)` terms.
5. For `Λ(γ) = ln Σ p₀ e^{−γU}`: `D_2(P_{γ+Δ}‖P_γ) = Λ(γ+2Δ) + Λ(γ) − 2Λ(γ+Δ)` (direct computation of
   `Σ P_{γ+Δ}²/P_γ`). Since `Λ'' = Var_{P_γ}(U) ≤ V`, the second difference is `≤ VΔ²` (apply the mean-value
   theorem twice). Summing `T` steps of size `β/T` gives `T · V(β/T)² = Vβ²/T`.
6. `Σ v_t (Δ_t − c/v_t)² = Σ v_t Δ_t² − 2cβ + c² Σ v_t⁻¹ = Σ v_t Δ_t² − β²/Σ v_t⁻¹` for `c = β/Σ v_j⁻¹`;
   the left side is a sum of non-negative terms, zero iff each `Δ_t = c/v_t`.
7–9. Linearity of expectation over the product law and independence: `Var(Σ f(X_i)/M) = Var_w(f)/M`;
   for 9 apply 7 to `g` under `p` and note `Var_p(g)/Z² = χ²(q‖p)`. For 8, partition `α` by the fibres of `T`.

## Novelty and prior work

Status: **known**. Every result is a finite-space restatement or elementary consequence of standard material:

- Feynman–Kac particle models: Del Moral, *Feynman–Kac Formulae* (Springer 2004, doi:10.1007/978-1-4684-9393-1);
  Del Moral, Doucet, Jasra, *On adaptive resampling strategies for sequential Monte Carlo methods*, Bernoulli 18
  (2012) 252–278 (doi:10.3150/10-BEJ335).
- Annealed importance sampling: Neal, *Stat. Comput.* 11 (2001) 125–139 (doi:10.1023/A:1008923215028).
- Sample size for importance sampling via KL: Chatterjee, Diaconis, *Ann. Appl. Probab.* 28 (2018) 1099–1135
  (doi:10.1214/17-AAP1326; arXiv:1511.01437). Their Theorem 1.1 has the form: if `n = e^{L+t}` then
  `E|I_n(f) − I(f)| ≤ ‖f‖_{L²(ν)} (e^{−t/4} + 2√P(log ρ(Y) > L + t/2))`; and if `n = e^{L−t}` then
  `P(I_n(1) ≥ 1−δ) ≤ e^{−t/2} + P(log ρ ≤ L − t/2)/(1−δ)`. Result 4 here is a different, weaker-looking
  statement (an `L¹` bound for the estimand `q(A_L)` via Chebyshev) and must not be cited as their theorem.
- Thermodynamic length and optimal schedules: Sivak, Crooks, *Phys. Rev. Lett.* 108 (2012) 190602
  (doi:10.1103/PhysRevLett.108.190602).
- ESS and Rao–Blackwell: Kish, *Survey Sampling* (Wiley 1965); Rao (1945, Bull. Calcutta Math. Soc. 37, 81–91; reprint doi:10.1007/978-1-4612-0919-5_16), Blackwell (1947, doi:10.1214/aoms/1177730497).

Search record (2026-12-06): arXiv full text of Chatterjee–Diaconis (arXiv:1511.01437) read for Theorem 1.1;
Crossref lookups for the DOIs above. No systematic search was made for a prior statement of the exact
combination in Results 4–6; nothing is claimed to be new. Earlier text calling Result 5 "Gaussian-tight" or
"exact on Gaussians" is withdrawn: the Lean theorem is an inequality on finite spaces and there is no Lean
statement about Gaussians. (As an informal remark, not formalized: tilting `N(0, σ²)` by `e^{−γx}` gives
`N(−γσ², σ²)` and then `D_2(P_{γ+Δ}‖P_γ) = σ²Δ² = VΔ²` on a continuous state space, so inequality 5(a) holds with
equality there; no claim is made about optimality of the constant over finite state spaces. A symbolic check of
this remark is in the Python tests.)

## Verification

Lean module `formal/Formal/Physics/FeynmanKacSMC.lean` (namespace `Solved.Physics.SMC`; imports
`Formal.Stats.Divergence` and `Formal.Stats.GoodhartBounds` for `finKL`, `finChi2`, `finRenyi2`, `finRelESS`,
`finMean`, `finVar`, `iidLaw`, `gibbsTilt`) proves Results 1–9. The Python tests
(`tests/test_feynman_kac_smc.py`) use independent oracles:

- Feynman–Kac mass versus the explicit sum over all paths;
- `1 + χ²` of product laws by enumerating the product space `X^T`;
- the `L¹` lower bound against exhaustive enumeration of all `N`-sample outcomes (floating point sanity, not a
  certificate);
- the IS normalizer variance by enumerating all `N`-sample outcomes with exact fractions;
- the schedule optimum versus random feasible and perturbed schedules, exactly;
- tempering costs for a Bernoulli family against `VΔ²` with Popoviciu's `V = 1/4`;
- a sympy computation of the Gaussian remark above (informal).

## Scope and limitations

- No sequential Monte Carlo algorithm, resampling scheme (other than i.i.d. draws), unbiasedness of the SMC
  normalizer estimate, or convergence/CLT result is formalized. No statement about SIS with Markov proposals.
- Result 4 is not the Chatterjee–Diaconis theorem; their results are cited as context.
- The Gaussian remark is not formalized.
- Result 5 requires the variance bound `sup_γ Var_{P_γ}(U) ≤ V` as a hypothesis; Popoviciu's inequality gives
  `V = (max U − min U)²/4` as a valid choice but is not used inside Lean.
