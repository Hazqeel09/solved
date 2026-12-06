# Common random numbers, antithetic variates and stratification on finite probability spaces

Motivation only: paired comparisons of stochastic simulations (same seed for both arms, mirrored seat assignment, partitioned sampling). No performance claim about any application is made; the mathematics below concerns finite probability spaces.

## Setting

* A finite probability space `(Ω, p)`: `Ω` finite, `p : Ω → ℝ`, `p ≥ 0`, `∑ p = 1` (the hypotheses are stated per theorem; identities that need only `∑ p = 1` or nothing say so).
* `E f = ∑ p(ω) f(ω)`, `Cov(f,g) = E[(f − E f)(g − E g)]`, `Var f = Cov(f,f)`. These are definitions from first principles; nothing is defined to equal a target formula.
* "Independent coupling" of `X = f(U)` and `Y = g(U')` means `U, U'` independent with law `p`; then `Var(X − Y) = Var X + Var Y`.
* Antithetic setting (Results 5–6): `Ω` is linearly ordered, `σ : Ω → Ω` is an involution with `p ∘ σ = p` and `σ` order-reversing (antitone).
* Stratification (Results 9–10): a map `s : Ω → ι` to a finite index set; `w_i = P(s = i)`, `m_i = E[f | s = i]`, `V_i = Var[f | s = i]` (both set to `0` when `w_i = 0`).
* Scalar results (Results 3, 7) use the `(σ_X, σ_Y, ρ)` parametrization with `ρ σ_X σ_Y = Cov`; they are elementary algebra.

## Results

1. (Bilinearity, textbook) For any weights `p`, `Var(c f + d g) = c² Var f + d² Var g + 2cd Cov(f,g)`; in particular `Var(f − g) = Var f + Var g − 2 Cov(f,g)`. Lean: `variance_lin`, `variance_sub`.
2. (Common random numbers; Glasserman and Yao 1992) `Var(f − g) < Var f + Var g` iff `Cov(f,g) > 0`; and if `p ≥ 0` then `Cov(f,g)² ≤ Var f · Var g`, attaining cases: `g = f` gives `Cov = Var f`, and `g = −f` gives `Cov = −Var f` (`cov_self_neg`; Cauchy–Schwarz equality `Cov² = Var f Var g` there additionally uses `Var(−f) = Var f`, which is not stated as a separate Lean theorem). Lean: `crn_variance_lt_iff`, `cov_sq_le`, `cov_self_neg`, `variance_sub_corr`.
3. (Elementary scalar form) For `σ_X, σ_Y > 0`, `ρ ≤ 1`: `v = σ_X² + σ_Y² − 2ρσ_Xσ_Y ≥ 0`, `v < σ_X² + σ_Y² ⇔ ρ > 0`, and `(σ_X² + σ_Y²)/v = 1/(1 − ρ)` when `σ_X = σ_Y`, `ρ < 1`. Lean: `crn_paired_variance`. Desynchronisation `ρ_sync → ρ_desync < ρ_sync` raises `v` by exactly `2(ρ_sync − ρ_desync)σ_Xσ_Y`. Lean: `rng_desync_penalty`.
4. (Chebyshev association inequality, weighted; Hardy–Littlewood–Pólya, *Inequalities*, Thm 43) On a linearly ordered finite probability space, for `f` monotone and `g` antitone, `Cov(f,g) ≤ 0`. Lean: `cov_nonpos_of_monotone_antitone`.
5. (Antithetic variates for monotone functions; Hammersley and Morton 1956, Rubinstein–Samorodnitsky–Shaked 1985) In the antithetic setting, for monotone `f`: `Var((f + f∘σ)/2) = (Var f + Cov(f, f∘σ))/2`, `Cov(f, f∘σ) ≤ 0`, hence `Var((f + f∘σ)/2) ≤ Var f / 2`, where `Var f / 2` is the variance of the mean of two independent draws. Lean: `antithetic_variance_le`.
6. (Attainment, strictness, necessity of monotonicity) (a) If `f(ω) + f(σω)` is constant the antithetic mean has variance `0` (`antithetic_zero_variance`). (b) On `Fin 3` with uniform `p`, `f = (0,1,2)`, `σ = (2,1,0)`: antithetic variance `0 < 1/3 = Var f/2` (`antithetic_strict_example`). (c) For `f = (0,1,0)` (not monotone) the antithetic variance `2/9` exceeds `1/9 = Var f/2` (`antithetic_can_hurt`).
7. (Elementary scalar forms) `(1+ρ)σ²/2 ≥ 0` for `ρ ≥ −1`, `< σ²/2 ⇔ ρ < 0`, `= 0` at `ρ = −1` (`antithetic_var_drop`); averaging `μ+b` and `μ−b`, and `(μ_A+b)−(μ_B−b)` with `(μ_A−b)−(μ_B+b)`, cancels the bias `b` (`seat_swap_unbiased`).
8. (Mirrored seats) If `σ` fixes the symmetric part `h` and negates the bias term `e`, then `((h+be)(ω) + (h+be)(σω))/2 = h(ω)` for every `b` and `ω`. Lean: `seat_swap_cancels_bias`.
9. (Law of total variance; e.g. Cochran 1977, *Sampling Techniques*, Ch. 5; Glasserman 2004, §4.3) For `p ≥ 0`: `Var f = ∑ w_i V_i + ∑ w_i (m_i − E f)²`. Lean: `total_variance_decomposition`.
10. (Proportional stratification) For `p ≥ 0`: `∑ w_i V_i ≤ Var f`, with equality iff `m_i = E f` for every `i` with `w_i ≠ 0`. Lean: `stratified_within_le`, `stratified_within_eq_iff`. The statement is about per-draw variances: with proportional allocation `n_i = n w_i` the stratified estimator has variance `(1/n)∑ w_i V_i` and the plain mean `(1/n) Var f` by independence of draws; this `1/n` scaling is a standard consequence of independence, checked in the tests by enumeration but **not formalized**.

## Proofs

1. Put `a = f − E f`, `b = g − E g`; `E(cf + dg) = cE f + dE g` by linearity of the finite sum, so `(cf+dg) − E(cf+dg) = c a + d b` and the expansion `p(ca+db)² = c²pa² + d²pb² + 2cd pab` summed gives the identity.
2. By 1, `Var(f−g) − (Var f + Var g) = −2Cov`. For `Cov² ≤ Var f Var g` apply Cauchy–Schwarz to the vectors `√p·a`, `√p·b` (needs `p ≥ 0`). `Cov(f,f) = Var f` by definition; for `g = −f` each factor `g − E g = −a`.
3. `v = (σ_X−σ_Y)² + 2(1−ρ)σ_Xσ_Y ≥ 0` for `ρ ≤ 1`; the equivalence is `2ρσ_Xσ_Y > 0`; with `σ_X = σ_Y = σ`, `v = 2σ²(1−ρ)`. The jump is the difference of the two linear expressions.
4. With `∑ p = 1`: `∑_{i,j} p_i p_j (f_i − f_j)(g_i − g_j) = 2(E[fg] − E f E g) = 2 Cov(f,g)`. For `i ≤ j`, `f_i ≤ f_j` and `g_i ≥ g_j`, so each term is `≤ 0`; the case `j ≤ i` is symmetric. (Standard proof: Hardy–Littlewood–Pólya, Thm 43.)
5. `σ` is an involution with `p∘σ = p`, hence a measure-preserving bijection: `E(h∘σ) = E h` for every `h`, so `Var(f∘σ) = Var f`. By 1 with `c = d = 1/2`, `Var((f + f∘σ)/2) = (Var f + Var f + 2 Cov(f,f∘σ))/4 = (Var f + Cov)/2`. If `f` is monotone and `σ` antitone then `f∘σ` is antitone, so 4 gives `Cov ≤ 0`.
6. (a) The mean is the constant `c/2`, whose variance is `0`. (b),(c) direct evaluation over three points: (b) `Var f = 2/3`, the antithetic mean is constant `1`; (c) `f∘σ = f`, `E f = 1/3`, `Var f = (1/3)(1/9 + 4/9 + 1/9) = 2/9`.
7. Algebra.
8. `h(σω) = h(ω)`, `e(σω) = −e(ω)`: the sum is `2h(ω)`.
9. Group the sum `∑_ω p(ω)(f(ω) − μ)²` by fibres of `s`. On a fibre of weight `w_i > 0`, write `f − μ = (f − m_i) + (m_i − μ)`; the cross term is `2(m_i − μ)∑_{fibre} p (f − m_i) = 0` because `m_i = ∑_{fibre} p f / w_i`; the remainder is `w_i V_i + w_i (m_i − μ)²`. If `w_i = 0` then `p = 0` on the fibre (`p ≥ 0`), both sides vanish.
10. The between term is a sum of nonnegative terms; it vanishes iff each `w_i (m_i − E f)² = 0`.

## Novelty and prior work

Textbook references without DOI (Hardy–Littlewood–Pólya, *Inequalities*; Cochran, *Sampling Techniques*) are cited in the text but not listed in the catalogue sources, since no verifiable URL was found.

All results are known: CRN and its guarantees (Glasserman and Yao 1992), antithetic variates and their monotonicity condition (Hammersley and Morton 1956; Rubinstein, Samorodnitsky and Shaked 1985), stratification and the law of total variance (Cochran 1977; Glasserman 2004). The entry is a formalization and re-derivation; `novelty = known`.

Search record (2026-12-06): arXiv API queries `all:"antithetic variates" AND all:monotone` and `all:"common random numbers" AND all:variance` returned only applied or unrelated papers; Mathlib contains Chebyshev's sum inequality (`Mathlib/Algebra/Order/Chebyshev.lean`, unweighted) and the measure-theoretic `ProbabilityTheory.condVar`, but no antithetic-variate, CRN or finite law-of-total-variance statement; GitHub code search (`gh search code`, language Lean, "antithetic variates") found no Lean development. No earlier Lean treatment found; the search may be incomplete. No novelty claim is made.

## Verification

* Lean: [CRNVariance.lean](../../formal/Formal/Stats/CRNVariance.lean), namespace `Formal.Stats.CRNVariance`.
* Python (`solved/crn_variance.py`, `tests/test_crn_variance.py`, `Fraction` throughout): the variance of paired and independent differences and of independent antithetic pairs are computed by enumerating the product space `Ω × Ω`, not by formula; antithetic inequality and identity are checked exhaustively over all monotone `f` with values in `{0,..,3}` on `n ≤ 5` points with random symmetric weights; strict, equality and non-monotone cases; the law of total variance on random partitions; the stratified estimator's exact variance by enumerating all joint draws (`= within/n` for proportional allocation, gain `= between/n`); input validation.

## Scope and limitations

Finite probability spaces only; no continuous or infinite-dimensional claim. The antithetic result is for a single linearly ordered index (one-dimensional monotone `f`); multivariate monotone `f` on product spaces (needs association/FKG) is not claimed. Allocation optimality (Neyman) and the `1/n` scaling of the estimators are not formalized.
