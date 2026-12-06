# Measurement cost of adaptive threshold screening: transportation lower bounds and a product-separable cohort bound

## Setting

- `Ω` is a finite outcome set; `K` arms; an environment is `ν : Fin K → Ω → ℝ` with each `ν_a` a probability vector. An *adaptive protocol of horizon T* is a finite decision tree: a leaf emits a decision probability `d ∈ [0,1]` (probability of declaring "above threshold"), a node pulls an arm and branches on the outcome. `E_ν[N_a]` is the expected number of pulls of arm `a`, `E_ν[dec]` the expected decision.
- `kl(a‖b)` is the binary KL divergence; `KL(p‖q) = Σ p log(p/q)` the finite KL divergence; `symKL(ε) = kl(ε‖1−ε) = (1−2ε) ln((1−ε)/ε)` for `ε ∈ (0, 1/2]`; `ε*(N,δ) = 1 − (1−δ)^{1/N}`.
- A **single-arm test** of arm `i` is a protocol with `K = 1`. Its *null* law `ν_i` and *alternative* law `ν'_i` (`ν'_i > 0`) encode "arm below / above the threshold".
- **Modelling assumption (product-separable protocol).** A product-separable protocol is a family of `N` single-arm protocols `π_i` run independently. In configuration `c ∈ {null, alt}^N` the probability that all `N` decisions are correct is taken to be `∏_i C_i(c_i)` with `C_i(null) = 1 − E_{ν_i}[dec_i]`, `C_i(alt) = E_{ν'_i}[dec_i]`. This product form is the modelling assumption (independence across arms); it is not derived from an underlying joint measure in Lean. The simultaneous guarantee is `∏_i C_i(c_i) ≥ 1 − δ` for **every** configuration `c`.
- **Modelling assumption (tail bound, Result 6 only).** Each arm's error is assumed to be at most `exp(−nΔ²/(8σ²))` at sample size `n`.
- Margin class (motivation only): Gaussian arms with `|μ_i − τ| ≥ Δ/2`. The two members `τ ∓ Δ/2` of this class on opposite sides of the threshold have per-sample KL `Δ²/(2σ²)`. (Earlier drafts used `Δ²/(8σ²)`, the KL to an alternative *at* the threshold; that alternative is outside the margin class, so no correctness is required there and that value is not a valid lower-bound constant.)

## Results

1. (KL decomposition and transportation lemma; Kaufmann–Cappé–Garivier 2016, Lemma 1 (stated there for stopping times and mutually absolutely continuous laws; here the finite tree version with `ν' > 0`)) For a valid protocol and `ν'` strictly positive with `0 < E_{ν'}[dec] < 1`: `kl(E_ν[dec] ‖ E_{ν'}[dec]) ≤ Σ_a E_ν[N_a] KL(ν_a‖ν'_a)`, and the trajectory KL equals the right side. Lean: `Solved.Stats.Screening.protocolKL_eq_sum_expectedPulls`, `Solved.Stats.Screening.adaptive_transportation_lemma`.
2. (Binary-KL monotonicity, elementary) If `0 ≤ a ≤ δ < 1/2` and `1−δ ≤ b < 1` then `symKL(δ) ≤ kl(a‖b)`. Lean: `Solved.Stats.Screening.symKL_le_binKL_of_errors`.
3. (Single-arm lower bound; Kaufmann–Cappé–Garivier 2016 type) If a valid protocol has `E_ν[dec] ≤ δ`, `1−δ ≤ E_{ν'}[dec] < 1`, `0 < δ < 1/2`, and `ν'` differs from `ν` only on arm `i`, then `symKL(δ) ≤ E_ν[N_i] KL(ν_i‖ν'_i)`. Lean: `Solved.Stats.Screening.adaptive_arm_pulls_lower`.
4. (Convexity of `symKL`, elementary) `symKL` is antitone and convex on `(0, 1/2]` (`symKL'' = 1/(ε(1−ε))² > 0`). Lean: `Solved.Stats.Screening.symKL_antitone_and_convex`.
5. (Jensen step, conditional arithmetic lemma) For `ε_i ∈ (0,1/2]`, `1−δ ≤ ∏(1−ε_i)`, `0<δ<1/2`, `d>0` and **assumed** `m_i ≥ symKL(ε_i)/d`: `Σ m_i ≥ (N/d) symKL(ε*(N,δ))`. Lean: `Solved.Stats.Screening.symKL_sum_lower_of_prod_error`.
   (5') (Cost bound for product-separable protocols, new combination) Let `π_i` be valid single-arm protocols with laws `ν_i` and `ν'_i > 0`, `KL(ν_i‖ν'_i) ≤ d`, (`E_{ν'_i}[dec_i] < 1`; this hypothesis is redundant: `E_{ν'}[dec]=1` with `ν'>0` forces `E_ν[dec]=1`, contradicting the FWER hypothesis, but redundancy is not proved in Lean), and suppose `∏_i C_i(c_i) ≥ 1−δ` for every configuration `c`, `0<δ<1/2`. Then `Σ_i E_{ν_i}[N_i] ≥ (N/d) symKL(ε*(N,δ))`. The per-arm error rates `ε_i = max(E_{ν_i}[dec], 1−E_{ν'_i}[dec])` and `0 < ε_i < 1/2` are derived. Lean: `Solved.Stats.Screening.product_separable_cost_lower`.
6. (Union bound under an assumed tail; conditional) If `err_i ≤ exp(−nΔ²/(8σ²))` for all `i` and `n ≥ (8σ²/Δ²) ln(N/δ)` then `Σ err_i ≤ δ`. Lean: `Solved.Stats.Screening.union_bound_equal_allocation`.
7. (Comparison, elementary) For `N ≥ 1`, `0<δ<1/2`: `δ/N ≤ ε*(N,δ) ≤ −ln(1−δ)/N` and `symKL(ε*) < ln(N/δ)`. Lean: `Solved.Stats.Screening.symKL_star_lt_log_ratio`.

**Corrected claim.** Earlier text asserted that the lower bound matches the equal-allocation cost "to leading constant 1". That is not supported: with the margin-class KL `d = Δ²/(2σ²)` the ratio (equal-allocation total cost)/(lower bound) equals `4 ln(N/δ)/symKL(ε*)`, which exceeds 4 and tends to 4 as `N/δ → ∞` (i.e. `N → ∞` or `δ → 0`). Argument: `ε* ≤ −ln(1−δ)/N ≤ 2ln2·δ/N` for `δ ≤ 1/2` (Result 7 and convexity of `−ln(1−δ)`), so `ε* → 0`, `ln((1−ε*)/ε*) ≥ ln(N/δ) − ln(2ln2) + ln(1−ε*)`, hence `symKL(ε*)/ln(N/δ) → 1`; with Result 7 (`symKL(ε*) < ln(N/δ)`) the ratio is above 4 for all `N, δ`. The tests certify `4 < ratio < 4.001` at `N = 10⁴, δ = 10⁻⁴`. Closing this factor is not claimed.

## Proofs

**1.** Induction on the tree. At a leaf both sides are `0`. At a node pulling arm `a` with children `π_ω`: the trajectory KL splits as `KL(ν_a‖ν'_a) + Σ_ω ν_a(ω) KL(P^{π_ω}_ν‖P^{π_ω}_{ν'})`, giving the decomposition. For the inequality apply the log-sum inequality to `(ν_a(ω)u_ω, ν'_a(ω)v_ω)` and `(ν_a(ω)(1−u_ω), ν'_a(ω)(1−v_ω))` with `u_ω = E_ν^{π_ω}[dec]`, `v_ω = E_{ν'}^{π_ω}[dec]`, obtaining `kl(Σν_a u ‖ Σν'_a v) ≤ KL(ν_a‖ν'_a) + Σ_ω ν_a(ω) kl(u_ω‖v_ω)`; branches with `v_ω ∈ {0,1}` force `u_ω = v_ω` by positivity of `ν'`. (Kaufmann–Cappé–Garivier 2016.)

**2.** `a ↦ kl(a‖b)` is decreasing on `[0,b]` and `b ↦ kl(a‖b)` increasing on `[a,1)`... applied in turn: `kl(a‖b) ≥ kl(δ‖b) ≥ kl(δ‖1−δ) = symKL(δ)`.

**3.** Combine 1 and 2; terms with `a ≠ i` vanish because `ν'_a = ν_a`.

**4.** Direct differentiation: `symKL'(ε) = −2 ln((1−ε)/ε) − (1−2ε)/(ε(1−ε)) ≤ 0` and `symKL'' = 1/(ε(1−ε))² > 0`.

**5.** Let `ε̄ = mean ε_i`. `ln u ≤ u−1` with `u = (1−ε_i)/(1−ε̄)` gives `Σ ln(1−ε_i) ≤ N ln(1−ε̄)`; with `ln(1−δ) ≤ Σ ln(1−ε_i)` this gives `ε̄ ≤ ε*`. Jensen (4) and antitonicity give `Σ symKL(ε_i) ≥ N symKL(ε̄) ≥ N symKL(ε*)`.

**5'.** Put `e_i = E_{ν_i}[dec]`, `e'_i = E_{ν'_i}[dec]`, `ε_i = max(e_i, 1−e'_i)`. Choose the configuration `c_i = alt` iff `e'_i ≤ 1−e_i`; then `C_i(c_i) = min(1−e_i, e'_i) = 1−ε_i`, so the hypothesis at this `c` is `1−δ ≤ ∏(1−ε_i)`. Each factor `1−ε_i ∈ [0,1]`, so `∏ ≤ 1−ε_i`, whence `ε_i ≤ δ < 1/2`; `ε_i ≥ 1−e'_i > 0`. Apply 3 with `K=1` and error level `ε_i`: `symKL(ε_i) ≤ E_{ν_i}[N_i] KL(ν_i‖ν'_i) ≤ E_{ν_i}[N_i]·d`. Conclude by 5 with `m_i = E_{ν_i}[N_i]`.

**6.** `n ≥ (8σ²/Δ²) ln(N/δ)` gives `exp(−nΔ²/(8σ²)) ≤ δ/N`; sum over `N` arms.

**7.** Bernoulli's inequality `(1−δ/N)^N ≥ 1−δ` gives the left bound; `ln x ≤ x−1` with `x=(1−δ)^{1/N}` gives the right bound; then `(1−ε*)/ε* < N/δ` and `1−2ε* < 1`.

## Novelty and prior work

- Results 1–3 are known (Kaufmann–Cappé–Garivier, JMLR 17 (2016); the thresholding bandit setting is Locatelli–Gutzeit–Carpentier, ICML 2016). The Lean statements are finite-outcome formalizations.
- Results 4, 5, 5', 7 are elementary. The union of 3 with a product-FWER hypothesis and Jensen over `symKL` (result 5') appears to be new as a stated combination; FWER and FDR control in bandit multiple testing is treated earlier (e.g. Jamieson–Jain, arXiv:1809.02235; I did not re-check what lower bounds they prove), and the combination here is much weaker than those results. Recorded as `mixed`.
- Search record (2026-12-06, web search, standard mode): "thresholding bandit FWER sample-complexity lower bound log(N/delta)": found Locatelli et al., Jamieson–Jain, Chen–Li–Qiao; no statement of the product-separable `symKL(ε*)` bound found. GitHub and Mathlib were not searched for prior Lean versions of the transportation lemma. The search may be incomplete.

## Verification

Lean module `formal/Formal/Stats/ThresholdScreening.lean` (namespace `Solved.Stats.Screening`). Python `solved/classification_cost.py` (exact `Fraction` trees, `mpmath.iv` enclosures) and `tests/test_cohort_classification_cost.py`, independent of the proofs:
- all 885 distinct depth-≤2 two-arm decision trees (leaf decisions in `{0,1/2,1}`) against three environment pairs: trajectory KL computed from explicit path distributions equals `Σ E[N_a] KL` (interval overlap), and the transportation inequality is never refuted; plus fixed-seed random depth-3 trees;
- all 147 depth-≤2 single-arm trees: `symKL(ε) ≤ E[N]·KL`;
- all 21 609 pairs of single-arm trees (`N=2`, `δ=2/5`) whose worst-configuration correct probability is ≥ `1−δ`: total cost `≥ (2/d) symKL(ε*)` (oracle for 5');
- grid checks of monotonicity and convexity of `symKL`, interval checks of 7, the factor-4 correction;
- exact binomial tails vs `exp(−nΔ²/(8σ²))` for Bernoulli arms (Hoeffding, `σ=1/2`) as an oracle for the assumed tail in 6.

## Scope and limitations

- No Gaussian model is formalized: the Gaussian KL `Δ²/(2σ²)` and the Gaussian tail are used only in motivation and tests. The lower bound is for finite outcome spaces with the KL as a parameter `d`.
- Independence across arms is a modelling assumption (product form of the joint correct probability); correlated adaptive protocols are not covered by 5'. Result 3 holds without independence.
- Result 6 is conditional on the tail bound; the sub-Gaussian tail is not derived in Lean.
- No claim of matching constants (see Corrected claim). Hoeffding's inequality (1963) is cited, not formalized.

## References

- Kaufmann, Cappé, Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models*, JMLR 17 (2016) 1–42. <https://jmlr.org/papers/v17/kaufman16a.html>
- Locatelli, Gutzeit, Carpentier, *An optimal algorithm for the Thresholding Bandit Problem*, ICML 2016. arXiv:1605.08671
- Chen, Li, Qiao, *Nearly Instance Optimal Sample Complexity Bounds for Top-k Arm Selection*, AISTATS 2017. arXiv:1702.03605
- Jamieson, Jain, *A Bandit Approach to Multiple Testing with False Discovery Control*, NeurIPS 2018. arXiv:1809.02235 (title and authors verified against the arXiv API).
- Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, J. Amer. Statist. Assoc. 58 (1963). doi:10.1080/01621459.1963.10500830
