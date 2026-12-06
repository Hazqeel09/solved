# Bradley–Terry and Elo: transitivity, cycle impossibility, NLL curvature, Hoeffding sample size, Elo update moments

## Setting

- `σ(d) = 1/(1 + e^{-d})` (`btProb`). The Bradley–Terry model gives player `i` beating `j` the probability `σ(r_i - r_j)` for real ratings `r` (Bradley and Terry 1952).
- A *game sequence* is `N` independent Bernoulli(`μ`) outcomes (`true` = win by the first player). In Lean it is the finite product space `Fin N → Bool` with weight `bernW μ ω = ∏ᵢ (μ if ωᵢ else 1-μ)`; `wins ω` is the number of wins.
- The Elo update after one game with result `y ∈ [0,1]` (`y ∈ {0,1}` in practice), predicted probability `p ∈ (0,1)` and rate `K > 0` is `r' = r + K(y - p)`. `p_true ∈ [0,1]` is the actual win probability, so `y` is Bernoulli(`p_true`).

No modelling assumption beyond the definitions above is used. In particular, no claim is made that real players follow the Bradley–Terry model.

## Results

1. (Bradley and Terry 1952; classical.) For all `r₁, r₂, r₃`: `0 < σ(r₁-r₂) < 1`, `σ(r₁-r₂) + σ(r₂-r₁) = 1`, and `logit σ(r₁-r₃) = logit σ(r₁-r₂) + logit σ(r₂-r₃)`. Lean: `Formal.Stats.BradleyTerry.bt_transitivity_odds`.
2. (Elementary.) For all real `r₁, r₂, r₃`, `min(σ(r₁-r₂), σ(r₂-r₃), σ(r₃-r₁)) ≤ 1/2`. So a one-dimensional rating cannot give a strict cycle `A > B > C > A` with all three win probabilities above `1/2`. Lean: `Formal.Stats.BradleyTerry.intransitive_cycle_wall`.
3. (Textbook logistic regression.) `ℓ(d) = ln(1 + e^{-d})` satisfies `ℓ'(d) = -(1 - σ(d))`, `ℓ''(d) = σ(d)(1 - σ(d)) ∈ (0, 1/4]`; hence `ℓ` is strictly convex on `ℝ`. Lean: `Formal.Stats.BradleyTerry.bt_nll_strict_convex` (derivatives and bounds) and `Formal.Stats.BradleyTerry.bt_nll_strictConvexOn` (`StrictConvexOn ℝ univ ℓ`).
4. (Hoeffding 1963; Boucheron, Lugosi and Massart 2013, Ch. 2; elementary margin bound.)
   a. For `Δ > 0`: `0 < σ(Δ) - 1/2 ≤ Δ/4`. Lean: `bt_margin_le`.
   b. The weights `bernW μ` sum to `1` on `Fin N → Bool`. Lean: `bernW_sum`.
   c. For `1/2 ≤ μ ≤ 1` and every `N`: `P(2·wins ≤ N) ≤ exp(-2N(μ - 1/2)²)`. Lean: `bern_lower_tail`.
   d. For `Δ > 0`, `δ > 0` and `ln(1/δ) ≤ 2N(σ(Δ) - 1/2)²`: `P(2·wins ≤ N) ≤ δ` when `μ = σ(Δ)`, so `N ≥ ln(1/δ)/(2m²)` games with `m = σ(Δ) - 1/2` suffice for the observed winner to be the stronger player with probability at least `1 - δ` (ties counted as errors). Lean: `bt_hoeffding_sample_sufficient`.
   e. The Hoeffding sufficient size is at least `8 ln(1/δ)/Δ²` for `0 < δ < 1`. Lean: `hoeffding_size_ge`.
   - Result 4 is a *sufficient* sample size. It is not a lower bound on the number of games any test needs; no necessity statement is claimed.
5. (Elementary.) For `K > 0`, `y ∈ [0,1]`, `p ∈ (0,1)`, `p_true ∈ [0,1]`:
   a. `|K(y - p)| < K`;
   b. `p_true·K(1-p) + (1-p_true)·K(0-p) = K(p_true - p)` (expected drift; zero iff `p = p_true`);
   c. `K² p_true(1-p_true) ≤ K²/4`, and this equals the variance of the increment: `p_true (K(1-p) - K(p_true-p))² + (1-p_true)(K(0-p) - K(p_true-p))² = K² p_true(1-p_true)`.
   Lean: `Formal.Stats.BradleyTerry.elo_kfactor_drift`.

## Proofs

1. `logit σ(d) = d` since `σ/(1-σ) = e^{d}`; the rest is algebra with `e^{-d} > 0`.
2. `σ(d) ≤ 1/2` iff `d ≤ 0`. The three differences `r₁-r₂, r₂-r₃, r₃-r₁` sum to `0`, so one is `≤ 0`.
3. Chain rule: `ℓ'(d) = -e^{-d}/(1+e^{-d}) = -(1-σ)`, `ℓ'' = σ(1-σ)` (derivative of `(1+e^{-t})⁻¹ - 1`); `σ(1-σ) ≤ 1/4` by `(σ - 1/2)² ≥ 0`. Strict convexity follows from Mathlib's second-derivative test `strictConvexOn_of_deriv2_pos`.
4. (a) With `u = Δ/2`, `σ(Δ) - 1/2 = (1 - e^{-Δ})/(2(1 + e^{-Δ}))`, so the claim is `1 - e^{-Δ} ≤ u(1 + e^{-Δ})`. Put `f(t) = (1+t)e^{-t} - (1-t)e^{t}`. Then `f(0) = 0` and `f'(t) = t(e^t - e^{-t}) ≥ 0` for `t ≥ 0`, so `f(u) ≥ 0`; multiplying by `e^{-u}` gives the claim.
   (c) Chernoff method. For `s ≥ 0` and `2·wins ≤ N`, `exp(s(N/2 - wins)) ≥ 1`, so `P(2·wins ≤ N) ≤ Σ_ω w(ω) exp(s(N/2 - wins ω))`. The summand factorises over trials, and a finite sum over `Fin N → Bool` of a product is the product of the one-trial sums (`Finset.prod_univ_sum`), giving `(μ e^{-s/2} + (1-μ)e^{s/2})^N`. By Hoeffding's lemma for a `[0,1]`-valued variable with mean `μ` (`Formal.Stats.MirrorDescent.hoeffding_bounded_mgf`, with `-s` in place of `s`), `μ e^{-s/2} + (1-μ)e^{s/2} ≤ exp(-s(μ - 1/2) + s²/8)`. Taking `s = 4(μ - 1/2) ≥ 0` yields `exp(-2(μ-1/2)²)` per trial and `exp(-2N(μ-1/2)²)` overall.
   (d) Combine (a) (for `μ - 1/2 > 0`), (c) and `exp(-2Nm²) ≤ exp(-ln(1/δ)) = δ`.
   (e) `m² ≤ Δ²/16` by (a); then `ln(1/δ)/(2m²) ≥ ln(1/δ)/(Δ²/8)`.
5. (a) `|y - p| < 1` because `y, p ∈ [0,1]` with `p ∈ (0,1)`. (b) and the variance identity are polynomial identities. (c) `x(1-x) ≤ 1/4`.

## Novelty and prior work

Known. Every result is classical: logistic transitivity and the Bradley–Terry model (Bradley and Terry 1952), logistic-regression curvature (any text on logistic regression, e.g. Hastie, Tibshirani and Friedman, *The Elements of Statistical Learning*, Ch. 4), and Hoeffding's inequality and lemma (Hoeffding 1963; Boucheron, Lugosi and Massart 2013, Ch. 2). The Elo update `r + K(y - p)` is stated as defined, with no source claimed for rating practice. Result 4 specialises Hoeffding's inequality to the logistic margin. The contribution is a machine-checked derivation of the Hoeffding step from Hoeffding's lemma on a finite product space, not new mathematics. No novelty search is claimed.

## Verification

- Lean: `formal/Formal/Stats/BradleyTerry.lean` (imports `Formal.Stats.MirrorDescent` for Hoeffding's lemma). See [FORMALIZATION.md](FORMALIZATION.md).
- Python: `tests/test_bradley_terry.py` against `solved/bradley_terry.py`. Independent oracles:
  - exact binomial tail versus brute-force enumeration of all `2^n` outcome vectors (`n ≤ 10`);
  - `exact tail ≤ exp(-2n m²)` with `mpmath.iv` interval arithmetic over rational `μ` and `n` up to 101;
  - exact minimal sample size versus the Hoeffding size (slack shown);
  - Elo increment moments by enumerating the two-point law, including `p_true ∈ {0,1}`;
  - interval-arithmetic check of the margin bound; exact check of the cycle wall; float finite-difference checks of the NLL derivatives (labelled non-certificates).

## Python-checked remarks (not Lean statements, not Results)

- `ℓ''(0) = 1/4` (the bound in result 3 is attained at `d = 0`, since `σ(0) = 1/2`).
- In sample cases the exact minimal number of games is strictly below the Hoeffding size.

## Scope and limitations

- Sufficiency only for sample size; no lower bound on the games needed is claimed or formalized (that would need a two-point testing argument such as Le Cam's).
- Results hold for the idealised i.i.d. Bernoulli model; they say nothing about Elo or Bradley–Terry fit to real data, nor about maximum-likelihood estimation error of the ratings themselves.
- Result 2 is about the one-dimensional logistic model only.
