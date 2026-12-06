# Equilibrium binding responses: pointwise occupancy bound (Owen-Horowitz), finite-fold odds-ratio and tanh ceilings

## Setting

**Class of responses (definition).** Fix `m >= 1` species, capacities `n = (n_1, ..., n_m)` in `N^m`, coefficients `0 <= alpha_i <= beta_i` indexed by `i` in the box `prod_k {0, ..., n_k}`, and concentrations `x` in `R_{>0}^m`:

```
r(x) = ( sum_i alpha_i prod_k x_k^{i_k} ) / ( sum_i beta_i prod_k x_k^{i_k} ),    D(x) := sum_i beta_i x^i > 0.
```

For `m = 1` this is `r(x) = (sum_{i<=n} alpha_i x^i)/(sum_{i<=n} beta_i x^i)`.

**Modelling assumption (not proved here).** In the linear framework of Martinez-Corral, Nam, DePace and Gunawardena (PNAS 2024), a Markov process at thermodynamic equilibrium with `n` binding sites for one ligand has an input-output response of this form, with `beta_i x^i` the Boltzmann weight of all microstates with `i` ligands bound and `alpha_i x^i` the weight of the "active" ones. This identification is taken from that paper. Every theorem below is a statement about the rational-function class above, with no Markov-chain content.

**Notation.** `C(x, x'; n) := prod_k max(x'_k/x_k, x_k/x'_k)^{n_k} >= 1`.

## Results

**Theorem 1** (`m = 1`, `n >= 0`, `x > 0`). (Owen and Horowitz 2023, Eqs. (13), (16) for 1.2 and the equality case; Stephan 2026 for the global form; see Novelty)
1. `D(x)^2 * x r'(x) = sum_{i,j=0}^n (i - j) alpha_i (beta_j - alpha_j) x^{i+j}`. Lean: `Solved.Biophysics.Hopfield.semilog_deriv_double_sum` (derivative by `Solved.Biophysics.Hopfield.polyResp_hasDerivAt`).
2. `|x r'(x)| <= n r(x)(1 - r(x)) <= n/4`. Lean: `Solved.Biophysics.Hopfield.pointwise_sharpness_bound`; the global form `|x r'| <= n/4` (Stephan 2026, Corollary 3.3) is `Solved.Biophysics.Hopfield.global_hopfield_barrier`.
3. Rigidity. If `n >= 1`, `0 < r(x_0) < 1` and `x_0 r'(x_0) = n r(x_0)(1 - r(x_0))` for a single `x_0 > 0`, then `beta_0 > 0`, `beta_n > 0` and `r(x) = beta_n x^n/(beta_0 + beta_n x^n)` for all `x > 0` (a Hill function of degree `n`, with `K^n = beta_0/beta_n`). Lean: `Solved.Biophysics.Hopfield.pointwise_sharpness_rigidity`.

**Theorem 2** (`m = 1`, `r(x) > 0`). `x r'(x)/r(x) + n r(x) <= n`, i.e. `x r'/r <= n(1 - r)`. This is Theorem 1.2 divided by `r`, in the notation `alpha_sel = x r'/r` of Martinez-Veracoechea and Frenkel (2011) for the log-log slope. Lean: `Solved.Biophysics.Hopfield.superselectivity_tradeoff`. (Owen and Horowitz 2023, Eq. (16), bound the same log-log slope by `n(1 - r)`.)

**Theorem 3** (general `m`; Owen-Horowitz (16) integrated along a path, one species). For `x, x'` in `R_{>0}^m` with `D(x), D(x') > 0`:
1. `r(x')(1 - r(x)) <= C(x, x'; n) r(x)(1 - r(x'))`. Lean: `Solved.Biophysics.Hopfield.multi_odds_ratio_barrier`.
2. (`m = 1`, `n >= 1`, `0 < x_1 < x_2`.) If `0 < r(x_1) < 1` and `r(x_2)(1 - r(x_1)) = (x_2/x_1)^n r(x_1)(1 - r(x_2))`, then `r` is the degree-`n` Hill function `beta_n x^n/(beta_0 + beta_n x^n)` with `beta_0, beta_n > 0`. Lean: `Solved.Biophysics.Hopfield.finite_fold_hill_rigidity`.

**Theorem 4** (general `m`, same hypotheses as Theorem 3).
1. `|r(x') - r(x)| <= (sqrt(C) - 1)/(sqrt(C) + 1)`. Lean: `Solved.Biophysics.Hopfield.multi_occupancy_separation`.
2. `(sqrt(C) - 1)/(sqrt(C) + 1) = tanh( (1/4) sum_k n_k |ln(x'_k/x_k)| )`, an identity. Lean: `Solved.Biophysics.Hopfield.separation_ceiling_eq_tanh`.
3. Attainment. For every `m`, `n`, `x`, `x'` there are coefficients `0 <= alpha <= beta`, supported on two opposite corners of the box, with equality in Theorem 3.1 and in Theorem 4.1 simultaneously. Lean: `Solved.Biophysics.Hopfield.multi_hopfield_attained`.

**Theorem 5** (general `m`; Owen-Horowitz (16) integrated, `theta_on, theta_off` in `(0, 1)`). If `r(x_on) >= theta_on` and `r(x_off) <= theta_off`, then `ln( theta_on(1 - theta_off) / (theta_off(1 - theta_on)) ) <= sum_k n_k |ln(x_on,k / x_off,k)|`. Lean: `Solved.Biophysics.Hopfield.occupancy_threshold_valency`. For one species with fold ratio `c = x_on/x_off > 1` this gives the necessary condition `n >= ln(required odds ratio)/ln c`. It is a necessary condition for the class above; it says nothing about any design, drug or therapy (motivation only: it quantifies how many binding sites an equilibrium switch needs).

## Proofs

**Theorem 1.1.** Write `N = sum alpha_i x^i`. By the quotient rule `x r' = x(N'D - N D')/D^2`, and `x N' D - x N D' = sum_{i,j} (i - j) alpha_i beta_j x^{i+j}`. The sum `sum_{i,j} (i - j) alpha_i alpha_j x^{i+j}` vanishes by the `i <-> j` antisymmetry; subtracting it gives the claim.

**Theorem 1.2.** Every term `alpha_i (beta_j - alpha_j) x^{i+j}` is `>= 0` and `|i - j| <= n`, so `|D^2 x r'| <= n sum alpha_i(beta_j - alpha_j) x^{i+j} = n N (D - N) = n D^2 r(1 - r)`. Divide by `D^2`. Also `r(1 - r) <= 1/4`.

**Theorem 1.3.** The slack is `D(x_0)^2 (n r(1 - r) - x_0 r') = sum (n - i + j) alpha_i (beta_j - alpha_j) x_0^{i+j}`, a sum of non-negative terms, and `n - i + j = 0` only for `(i, j) = (n, 0)`. Equality forces `alpha_i(beta_j - alpha_j) = 0` for all `(i, j) != (n, 0)`. Since `0 < r(x_0) < 1`, some `i_0` has `alpha_{i_0} > 0` and some `j_0` has `beta_{j_0} > alpha_{j_0}`; the pair `(i_0, j_0)` must be `(n, 0)`, and the same argument for every such index shows `alpha_i = 0` for `i < n` and `beta_j = alpha_j` for `j > 0`. Hence `alpha_0 = 0`, `beta_0 > 0`, `beta_j = alpha_j = 0` for `0 < j < n`, `alpha_n = beta_n > 0`.

**Theorem 2.** Divide Theorem 1.2 by `r > 0`.

**Theorem 3.1.** Clearing the positive denominator `D(x) D(x')`, `C r(x)(1 - r(x')) - r(x')(1 - r(x))` equals `sum_{i,j} alpha_i (beta_j - alpha_j) [ C x^i x'^j - x'^i x^j ] / (D(x) D(x'))`. Coordinatewise: if `x_k <= x'_k` then `(x'_k/x_k)^{n_k + j_k} >= (x'_k/x_k)^{i_k}` since `i_k <= n_k + j_k`; if `x'_k <= x_k` then `(x_k/x'_k)^{n_k + i_k} >= (x_k/x'_k)^{j_k}` since `j_k <= n_k + i_k`. Multiplying over `k` shows every bracket is `>= 0`.

**Theorem 3.2.** For `m = 1`, `x_1 < x_2`, equality forces every term with `(i, j) != (n, 0)` to vanish because `c^e` is strictly increasing in `e` for `c = x_2/x_1 > 1`; the conclusion follows as in Theorem 1.3.

**Theorem 4.1.** Put `a = r(x)`, `b = r(x')`, `t = sqrt(C) >= 1`. Theorem 3.1 gives `(b - a)(1 + (t^2 - 1)a) <= (t^2 - 1) a (1 - a)`, and
`(t - 1)(1 + (t^2 - 1)a) - (t + 1)(t^2 - 1) a (1 - a) = (t - 1)(1 - (t + 1)a)^2 >= 0`,
so `b - a <= (t - 1)/(t + 1)`. Swapping `x, x'` (`C` is symmetric) gives the bound for `a - b`.

**Theorem 4.2.** `ln C = sum_k n_k |ln(x'_k/x_k)|` and `tanh(u/2) = (e^u - 1)/(e^u + 1)` with `u = (1/2) ln C`.

**Theorem 4.3.** Take `i_on,k = n_k * 1[x_k <= x'_k]`, `i_off,k = n_k * 1[x_k > x'_k]`, `alpha = beta = (x^{i_on} t)^{-1}` at `i_on` and `beta = (x^{i_off})^{-1}`, `alpha = 0` at `i_off` (if `i_on = i_off` the statement is the degenerate case `C = 1`). Then `r(x) = 1/(t + 1)` and `r(x') = t/(t + 1)`; both equalities are verified by direct substitution.

**Theorem 5.** Theorem 3.1 with `r(x_off) <= theta_off`, `r(x_on) >= theta_on` and monotonicity of `r/(1 - r)` gives `theta_on(1 - theta_off)/(theta_off(1 - theta_on)) <= C`; take logarithms.

## Novelty and prior work

Recorded search, 2026-12-06 (the search may be incomplete):
- Stephan, arXiv:2606.11426v1 (read in full): Theorem 3.1 gives `|x r'| <= (M - m) n/4` (with `m, M` the extreme ratios `alpha_i/beta_i`); Corollary 3.3 gives the global bound `n/4` with equality iff `r` is a Hill function; Remark 3.4 (Bhatia-Davis) gives the pointwise bound `|x r'| <= (n/2) sqrt(r(1 - r))`. The proof uses covariance and Popoviciu's inequality. The paper has no `n r(1 - r)` bound, no odds-ratio bound and no multi-species statement.
- Comparison with Stephan: `n r(1 - r) <= (n/2) sqrt(r(1 - r))` because `r(1 - r) <= 1/4`, with equality only at `r = 1/2`; so Theorem 1.2 is stronger than Stephan's Remark 3.4 and implies his Corollary 3.3 inequality. Stephan's Hill-function equality case at the maximum is our Theorem 1.3 specialised to `r = 1/2`. Stephan's Theorem 3.1 (the `M - m` refinement, arbitrary real `alpha` with `beta >= 0`) is not reproduced here.
- Martinez-Corral et al., PNAS 2024 (doi:10.1073/pnas.2318329121): numerical evidence at `n = 4, 6` for the Hill function as barrier for their sharpness measure; no pointwise `r(1 - r)` bound found in the abstract or in the arXiv/bioRxiv text I could reach. Their sharpness measure differs from Stephan's, as Stephan notes.
- **Owen and Horowitz, "Size limits the sensitivity of kinetic schemes", Nat. Commun. 14, 1280 (2023), doi:10.1038/s41467-023-36705-8 (arXiv:2112.07777), Eqs. (13) and (16)**: for a detailed-balanced binding scheme, any set `X` of states and `pi_X` its steady-state probability, `d log pi_X/d log x = (<n_b>_X - <n_b>_{X^c})(1 - pi_X)`, whose modulus is at most `n(1 - pi_X)`. With `r = pi_X` this is exactly Theorem 2 (`x r'/r <= n(1 - r)`) and, multiplied by `r`, Theorem 1.2 (`|x r'| <= n r(1 - r)`). A response with real `0 <= alpha_i <= beta_i` is realised by splitting each occupancy level into an active and an inactive state. The equality characterisation (Theorem 1.3, single-point Hill rigidity) follows from their identity (16); Theorem 3.1 (one species) and Theorem 5 are (16) integrated along a path in log-coordinates (my reading; I did not carry out the integration for several species in their notation). Theorem 1.2 is also equivalent to `d logit(r)/d ln x <= n`, the classical local Hill-slope bound.
- Theorems 4.1 to 4.3: Owen and Horowitz Theorem 3.1 (the finite-fold odds-ratio bound) plus elementary algebra give the `(sqrt C - 1)/(sqrt C + 1)` ceiling and its `tanh` form; the Hill equality case gives the attaining witness. Their Appendix A proves the one-species 10%/90% case. I found no separate earlier statement of the multi-species ceiling or the two-corner witness, but they are routine consequences.
- Hopfield (1974) is the kinetic-proofreading paper (doi:10.1073/pnas.71.10.4135); the term "Hopfield barrier" is due to Estrada et al. (Cell 2016). Hopfield (1974) does not state any of these equilibrium bounds and is listed as background only.

Novelty decision: **known**. Theorems 1, 2, 3.1, 4 and 5 and the Hill equality case are Owen and Horowitz (2023, Eqs. (13), (16), Thm 3.1, App. A) and Stephan (2026); this entry formalizes and re-derives them, with multi-species notation and an explicit attainment witness.

## Verification

- Lean: `formal/Formal/Biophysics/HopfieldBarrier.lean` (see `FORMALIZATION.md`).
- Python `solved/hopfield_barrier.py`, `tests/test_equilibrium_hopfield_barrier.py`. Independent oracles: (i) microstate enumeration of `n`-site networks with random cooperativity and active fractions, differentiated symbolically with sympy, compared in exact rationals with the closed-form derivative; (ii) a two-species enumerated network checked against the odds-ratio bound and, in exact rational form `C(1 - d)^2 >= (1 + d)^2`, against the tanh ceiling; (iii) exact rational evaluation of the two-corner witness for perfect-square `C`, giving equality `r = 1/(t+1)`, `t/(t+1)`; (iv) a mpmath interval check that `(sqrt C - 1)/(sqrt C + 1)` equals the half-angle form `(e^{2u} - 1)/(e^{2u} + 1)` with `u = (1/4) sum n_k abs(ln(x_k'/x_k))` (`tanh` itself is not evaluated); (v) the failure of the bound when `alpha_i <= beta_i` is dropped (Stephan, Example 3.5), plus the exact Hill equality case and random slack cases. The float functions `occupancy_separation_ceiling`, `tanh_separation_ceiling` and `multi_hopfield_witness` are used only for non-certificate sanity checks.

## Scope and limitations

- Only the rational-function class above is treated; the derivation of that class from Markov graphs is cited (Martinez-Corral et al. 2024), not formalized.
- No claim is made about non-equilibrium systems (see `nonequilibrium-nonlinear-response`) or about any biological or therapeutic application.
- "Sharp" and "attained" are used only where Theorem 4.3 or Theorem 1.3 prove attainment. The inequality `n r(1 - r) <= n/4` is attained exactly by Hill functions at `x = K`.
- Stephan's `(M - m)` refinement and the case of coefficients outside `0 <= alpha <= beta` are not covered.
